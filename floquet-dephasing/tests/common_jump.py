"""Check a common zero-frequency channel in the Floquet basis.

Run against the exact source identified in test_floquet.py. Assumptions:
one Hermitian coupling, distinct active nonzero frequencies, diagonal k=0
as the only zero block, no k!=0 diagonal harmonics in exact arithmetic.
This demonstration handles the specified model only.
"""
from argparse import ArgumentParser
from pathlib import Path
import json

import numpy as np
from scipy.special import jv
import qutip as qt

from test_floquet import PI, S0, TEMP, load, callback, power, generator, same, errors


def grouped(m, basis, coupling, solver_heat, kmax=5, nt=100):
    """Turn off F(0) and add the common jump once, in the same basis."""
    x = m._floquet_X_matrices(basis, [coupling], kmax, nt)[0][0].to_array()
    if np.max(np.abs(np.diag(x).imag)) > 1.e-11:
        raise ValueError('A real diagonal is required')
    matrix = qt.Qobj(np.diag(np.diag(x).real))
    transitions = m.floquet_tensor(
        basis, [coupling], [callback(solver_heat, 0.)],
        w_th=TEMP if solver_heat else 0., kmax=kmax, nT=nt)
    return transitions + S0*qt.lindblad_dissipator(matrix)


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument('source', type=Path)
    args.add_argument('--output', type=Path)
    opt = args.parse_args()
    m = load(opt.source)
    gap, amp, freq = 1.3, 1.7, 4.4
    excited = qt.fock_dm(2, 1)
    h = [gap*excited, [amp*excited, lambda t: np.cos(freq*t)]]
    basis = m.FloquetBasis(h, 2*PI/freq, options={
        'method':'dop853', 'atol':1.e-12, 'rtol':1.e-12, 'nsteps':5000})
    ks = np.arange(-5, 6)
    detunings = gap + ks*freq
    weights = jv(ks, amp/freq)**2
    down, up = weights @ power(detunings), weights @ power(-detunings)
    expected = generator(np.array([[0., up], [down, 0.]]))
    expected += S0*qt.lindblad_dissipator(qt.sigmaz()).full()
    rows = []
    for q in (0, 1, 7):
        coupling = qt.sigmax() - qt.sigmaz() + q*qt.qeye(2)
        for heat in (False, True):
            result = grouped(m, basis, coupling, heat).full()
            same('grouped_tensor', result, expected, 2.e-9)
            raw = m.floquet_tensor(
                basis, [coupling], [callback(heat, S0)],
                w_th=TEMP if heat else 0., kmax=5, nT=100).full()
            residual = float(np.max(np.abs(raw-expected)))
            same('raw_defect', residual, S0*abs(q*q-1), 2.e-9)
            rows.append(dict(shift=q, solver_heat=heat, raw_error=residual,
                             corrected_error=float(np.max(np.abs(result-expected)))))
    result = json.dumps(dict(cases=rows, max_errors=errors), indent=2,
                        allow_nan=False, sort_keys=True)+'\n'
    print(result, end='')
    if opt.output:
        opt.output.write_text(result, encoding='utf8', newline='\n')


if __name__ == '__main__':
    main()
