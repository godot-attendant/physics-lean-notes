"""Independent matrix constructions for the validation programs."""
from pathlib import Path
import sys
import numpy as np
import cirq

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from solver import Channel,from_cirq_choi

OUT=ROOT/"results"
OUT.mkdir(exist_ok=True)


def choi(channel):
    p,q,z=channel.up,channel.down,channel.coherence
    J=np.diag([1-p,q,p,1-q]).astype(complex)
    J[0,3]=z
    J[3,0]=z.conjugate()
    return J


def chain(*gates):
    ops=[np.eye(2)]
    for gate in gates:
        ops=[a@b for b in ops for a in cirq.kraus(gate)]
    return cirq.kraus_to_choi(ops)


def gad(p,u):
    return chain(cirq.generalized_amplitude_damp(p,1-u*u))


def random_choi(rng,kind):
    p,q,m,r,t=rng.random(5)
    phase=np.exp(2j*np.pi*t)
    if kind=="bulk":
        return choi(Channel(p,q,m*np.sqrt((1-p)*(1-q))*phase))
    if kind=="surface":
        return choi(Channel(p,q,np.sqrt((1-p)*(1-q))*phase))
    if kind=="incoherent":
        return choi(Channel(p,q,0j))
    if kind=="phase":
        return chain(cirq.rz(2*np.pi*t),cirq.phase_damp(r))
    if kind=="rotation":
        return chain(cirq.generalized_amplitude_damp(p,q),cirq.rz(2*np.pi*t),
                     cirq.phase_damp(r))
    if kind=="thermal":
        return gad(.5+p/2,q)
    if kind=="pauli":
        return chain(cirq.depolarize(p),cirq.phase_flip(q))
    if kind=="amplitude":
        return chain(cirq.amplitude_damp(p))
    raise ValueError(kind)


def cases(n,seed=2183):
    rng=np.random.default_rng(seed)
    kinds=("bulk","surface","incoherent","phase","rotation","thermal","pauli","amplitude")
    for i in range(n):
        kind=kinds[i%len(kinds)]
        A,B=random_choi(rng,kind),random_choi(rng,kind)
        r=.5 if (i//len(kinds))%4==0 else float(rng.random())
        yield kind+f"_{i:04d}",A,B,r


def landmarks():
    A,B=gad(.55,.9),gad(.95,.8)
    for r in [0,.135,.18,.2295,.29,.4,.441,.46,.5,.65,.76,.78,.82,1]:
        yield f"thermal_{r}",A,B,r
    for p in [.55,1/1.72,.95,1]:
        C=gad(p,.9)
        D=gad(p,.8)
        for r in [8/17,.47,.475,.5,36/55,.7]:
            yield f"shared_{p:.6f}_{r:.6f}",C,D,r
    I=chain(cirq.I)
    Z=chain(cirq.Z)
    reset=chain(cirq.ResetChannel())
    for name,C,D,r in [
            ("zero",I,I,.5),("identical",A,A,.25),("orthogonal",I,Z,.5),
            ("reset",reset,I,.5),("dephase",I,chain(cirq.phase_damp(.6)),.5),
            ("depolarize",I,chain(cirq.depolarize(.75)),.5),
            ("excitation",gad(0,.7),gad(1,.7),.5)]:
        yield name,C,D,r


def difference(A,B,r):
    return r*A-(1-r)*B


def assisted(J,x):
    """Trace norm on the phase-aligned two-qubit pure state."""
    root=np.diag(np.sqrt([x,1-x,x,1-x]))
    return abs(np.linalg.eigvalsh(root@J@root)).sum()


def bare(J,x):
    """Output on a pure input at population x via explicit tensor contraction."""
    v=np.sqrt([x,1-x])
    out=np.einsum('aibj,i,j->ab',J.reshape(2,2,2,2),v,v)
    return abs(np.linalg.eigvalsh(out)).sum()
