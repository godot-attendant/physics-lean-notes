"""Independent rate, generator, and evolution tests for a pinned QuTiP file.

Only read and load the pinned source in a matching QuTiP 5.4.0 environment.
All population calculations use row = initial, column = final.
"""
import argparse
import hashlib
import importlib.util
from itertools import combinations
from pathlib import Path
import json

import numpy as np
from scipy.special import jv
import scipy
import qutip as qt
import qutip.solver.floquet as wheel
import qutip.core.environment as environment

from optimizers import scalar, projectors

SOURCE = '52f9252d40793f48781c27a158427258ab86fa65'
ENV = '81405c62faed9a2882df06c73cde027d99cdc852'
TEMP, ALPHA, WC = .73, .27, 9.2
PI = np.pi
BATH = qt.OhmicEnvironment(T=TEMP, alpha=ALPHA, wc=WC, s=1.)
S0 = 2*TEMP*ALPHA
TOL = 2.e-11
SEED = 2828
errors = {}


def blob(path):
    data = Path(path).read_bytes().replace(b'\r\n', b'\n')
    return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()


def load(path):
    if qt.__version__ != '5.4.0' or blob(environment.__file__) != ENV:
        raise RuntimeError('Expected the pinned BosonicEnvironment in QuTiP 5.4.0')
    if blob(path) != SOURCE:
        raise RuntimeError('Unexpected Floquet source file')
    spec = importlib.util.spec_from_file_location('qutip.solver.research_floquet', path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def same(label, actual, reference, tol=TOL):
    error = float(np.max(np.abs(np.asarray(actual)-np.asarray(reference))))
    if not np.isfinite(error) or error > tol:
        raise AssertionError((label, error, tol))
    errors[label] = max(errors.get(label, 0.), error)


def power(w):
    """Ohmic reference, independent of the callback conversion."""
    w = np.asarray(w, dtype=float)
    b = 2*ALPHA*np.abs(w)*np.exp(-np.abs(w)/WC)
    n = np.zeros_like(w)
    mask = w != 0
    n[mask] = 1./np.expm1(np.abs(w[mask])/TEMP)
    return np.where(mask, b*(n+(w>0)), S0)


def bare(w):
    """Pass w_th=TEMP to the solver. At zero, set the bare value to zero."""
    w = np.asarray(w)
    return np.where(w>0, BATH.spectral_density(np.maximum(w, 0.))/PI, 0.)


def callback(solver_heat, zero):
    """zero is c, the total coefficient after the solver's 2π factor."""
    def value(w):
        arr = np.asarray(w)
        raw = bare(arr) if solver_heat else BATH.power_spectrum(arr)/(2*PI)
        return np.where(arr==0, zero/(2*PI), raw)
    return value


def generator(A):
    """Sum jump dissipators rather than reproducing the tensor's CSR layout."""
    n = len(A)
    out = np.zeros((n*n,n*n), dtype=complex)
    for i in range(n):
        for j in range(n):
            jump = qt.basis(n,j)*qt.basis(n,i).dag()
            out += A[i,j]*qt.lindblad_dissipator(jump).full()
    return out


def noise_test(m):
    rng = np.random.default_rng(SEED)
    count = 0
    for n in [2,3,4,5,8]:
        E = np.sort(rng.uniform(-1., 1., size=n))
        for K in [0,1,3]:
            period = .86
            delta = m._floquet_delta_tensor(E,K,period)
            same('delta_reversal',delta, -delta.transpose(1,0,2)[:,:,::-1])
            same('power_spectrum', BATH.power_spectrum(delta),power(delta))
            raw = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            X = {0:(raw+raw.T.conj())/2}
            for k in range(1,K+1):
                z = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
                np.fill_diagonal(z,0.)
                X[k] = z/(1+k)
                X[-k] = X[k].T.conj()
            data = [{k:qt.Qobj(x).data for k,x in X.items()}]
            target = sum(np.abs(X[k])**2 * power(delta[:,:,K+k]) for k in X)
            for heated in [False,True]:
                s = callback(heated,S0)
                g = m._floquet_gamma_matrices(data,delta,[s])
                A = m._floquet_A_matrix(delta,g,TEMP if heated else 0.)
                same('paired_rates',A.to_array(),target)
                R = m._floquet_master_equation_tensor(A).to_array()
                same('dissipator_tensor',R,generator(target))
                same('trace_preservation',np.eye(n).ravel()@R,0.)
                # Compare the shared jump to the rate tensor at fixed transitions.
                off = target.copy()
                np.fill_diagonal(off,0.)
                d = np.diag(X[0]).real
                shared = generator(off) + S0*qt.lindblad_dissipator(qt.Qobj(np.diag(d))).full()
                expected = (-S0 * np.outer(d,d)).astype(complex)
                np.fill_diagonal(expected,0.)
                same('shared_vs_projectors', R-shared, np.diag(expected.flatten(order='F')))
                count += 1
    return count


def layout_test(m):
    comparisons = []
    for n in [2,3,4,8,9,20]:
        A = np.arange(1,n*n+1,dtype=float).reshape(n,n)/(n*n)
        a = qt.Qobj(A).data
        pinned = m._floquet_master_equation_tensor(a).to_array()
        released = wheel._floquet_master_equation_tensor(a).to_array()
        same('layout_reference',pinned,generator(A))
        same('layout_trace',np.eye(n).ravel()@pinned,0.)
        comparisons.append({'N':n, 'maximum_wheel_difference':float(np.max(abs(released-pinned))),
                            'wheel_trace_error':float(np.max(abs(np.eye(n).ravel()@released)))})
    return comparisons


def qutrit(m):
    """Actual static Floquet tensor. The same physical jump is shifted by I."""
    H = qt.Qobj(np.diag([0.,.71,1.83]))
    fb = m.FloquetBasis(H,T=.71, options={'atol':1e-13,'rtol':1e-13,'method':'dop853'})
    values = []
    for shift in [0,1,7]:
        d = np.array([-1,0,1])+shift
        D = qt.Qobj(np.diag(d))
        err,c = scalar(d.tolist())
        err2,p = projectors(d.tolist())
        ref = S0*qt.lindblad_dissipator(D).full()
        for coeff in [0., S0, S0*float(c)]:
            R = m.floquet_tensor(fb,[D],[callback(True,coeff)],w_th=TEMP,kmax=0,nT=64).full()
            expected = generator(np.diag(coeff*d**2))
            same('qutrit_scalar', R,expected, 1.e-9)
            delta = float(np.max(np.abs(R-ref)))
            if coeff == S0*float(c):
                same('qutrit_scalar_optimum', delta,S0*float(err)/2,1.e-9)
            values.append(dict(shift=shift,c=float(coeff),worst_coherence_error=delta))
        P = [qt.fock_dm(3,i) for i in range(3)]
        cbs = [callback(False,S0*float(v)) for v in p]
        A = m.floquet_tensor(fb,P,cbs,w_th=0.,kmax=0,nT=64).full()
        same('qutrit_projector_optimum',np.max(np.abs(A-ref)),S0*float(err2)/2,1.e-9)
    return values


def drive_test(m):
    # A longitudinally modulated splitting has Fourier magnitudes |J_k(a/Ω)|.
    rate_gap, drive, omega = 1.3, 1.7, 4.4
    T = 2*PI/omega
    one = qt.fock_dm(2,1)
    H = [rate_gap*one,[drive*one,lambda t: np.cos(omega*t)]]
    opts = {'atol':1.e-12,'rtol':1.e-12,'nsteps':5000,'method':'dop853'}
    fb = m.FloquetBasis(H,T,options=opts)
    K = 5
    ks = np.arange(-K,K+1)
    d = rate_gap + ks*omega
    weights = jv(ks,drive/omega)**2
    same('quasienergies',fb.e_quasi,[0.,rate_gap],1.e-9)
    X = m._floquet_X_matrices(fb,[qt.sigmax()],K,100)[0]
    same('bessel_weights',[abs(X[k].to_array()[1,0])**2 for k in ks], weights, 2.e-9)
    hot = power(d)
    cold = power(-d)
    down, up = weights @ hot, weights @ cold
    surplus = weights @ ((hot+cold)/np.expm1(np.abs(d)/TEMP))
    t = np.linspace(0.,2.5,61)
    def curve(a,b):
        return (b+a*np.exp(-(a+b)*t))/(a+b)
    target = curve(down,up)
    twice = curve(down+surplus, up+surplus)
    records = {}
    for label, heat, temp, args, reference in [
            ('solver_heat', True, TEMP, {}, target),
            ('direct_power',False,0.,{},target),
            ('two_heat_factors',False,TEMP,{},twice),
            ('args_fallback',False,0.,{'w_th':TEMP},twice)]:
        result = m.fmmesolve(fb,one,t,[qt.sigmax()],[callback(heat,S0)],T,temp,
                             e_ops=[one],options={**opts, 'progress_bar':''},args=args)
        p = np.real(np.asarray(result.expect[0]))
        same('fmmesolve_'+label,p,reference,1.e-8)
        records[label] = dict(final_excited_population=float(p[-1]),
                              worst_error_to_physical=float(np.max(np.abs(p-target))))
    if np.max(abs(twice-target)) < .01:
        raise AssertionError('The two thermal factors were not discriminated.')
    return dict(gap=rate_gap,drive=drive,omega=omega,kmax=K,down=float(down),up=float(up),
                extra_per_direction=float(surplus),data=records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    m = load(args.source)
    result = dict(qutip=qt.__version__,numpy=np.__version__,scipy=scipy.__version__,
                  solver_blob=SOURCE,environment_blob=ENV,released_solver_blob=blob(wheel.__file__),
                  seed=SEED,temperature=TEMP,alpha=ALPHA,cutoff=WC,s0=S0,
                  paired_tensor_cases=noise_test(m), layout=layout_test(m),
                  qutrit=qutrit(m), drive=drive_test(m),max_absolute_errors=errors)
    text = json.dumps(result,indent=2,sort_keys=True,allow_nan=False)+'\n'
    print(text,end='')
    if args.output:
        args.output.write_text(text,encoding='utf8',newline='\n')


if __name__ == '__main__':
    main()
