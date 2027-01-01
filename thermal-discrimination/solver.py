"""Binary phase-covariant qubit discrimination, with no generic optimizer."""
from dataclasses import dataclass
from math import sqrt, hypot, isfinite


@dataclass(frozen=True)
class Channel:
    up: float
    down: float
    coherence: complex

    def __post_init__(self):
        if not (0 <= self.up <= 1 and 0 <= self.down <= 1):
            raise ValueError("Transition probabilities must be in [0,1]")
        if not abs(self.coherence) <= sqrt((1-self.up)*(1-self.down)) + 2e-14:
            raise ValueError("Violation of the complete positivity bound")


@dataclass(frozen=True)
class Result:
    assisted: float
    bare: float
    ground_weight: float
    bare_ground_weight: float
    margin: float
    strict: bool


def _solve(a,b,c,d,z):
    A,B,C,D=abs(a),abs(b),abs(c),abs(d)
    w=A+B
    t=D+C
    if t>w:
        m,y,margin=_solve(d,c,b,a,z)
        return m,1-y,margin
    h=w-t
    raw=abs(z)**2-max(a*d,0)
    tau=2*raw-A*h
    if tau<=0:
        return w,1.,tau/2
    L=A+D+h
    K=A*h*(2*D+h)
    # Divide numerator and denominator by tau before squaring any small term.
    # K/tau overflow can only affect a gain below the floating-point range.
    ratio=K/tau
    rad=hypot(ratio,sqrt(ratio)*sqrt(2*L),
              sqrt(2*tau+4*A*(D+h)+h*(2*D+h)))
    delta=tau/(ratio+L+rad)
    # The geometric mean form avoids cancellation in the contact coefficient.
    u=sqrt(delta)*sqrt(2*A+delta)
    v=sqrt(delta+h)*sqrt(2*D+delta+h)
    return w+delta,v/(u+v),tau/2


def calculate(first,second,prior=.5):
    """Return trace-norm biases. Success is (1+bias)/2. For exact ties use rational.py."""
    if not 0<=prior<=1:
        raise ValueError("Prior must be a probability")
    p=prior
    q=1-p
    b=p*first.up-q*second.up
    c=p*first.down-q*second.down
    a=p*(1-first.up)-q*(1-second.up)
    d=p*(1-first.down)-q*(1-second.down)
    z=p*first.coherence-q*second.coherence
    return from_difference(a,b,c,d,z)


def from_difference(a,b,c,d,z):
    """Real a,b,c,d are column-ordered. The Choi diagonal is a,c,b,d."""
    if any(getattr(t, "imag", 0)!=0 for t in (a,b,c,d)):
        raise ValueError("Choi diagonal must be real")
    a,b,c,d=map(lambda t:float(t.real),(a,b,c,d))
    z=complex(z)
    scale=max(abs(a),abs(b),abs(c),abs(d),abs(z))
    if not all(isfinite(abs(t)) for t in (a,b,c,d,z)):
        raise ValueError("Nonfinite Choi data")
    if scale==0:
        return Result(0.,0.,1.,1.,0.,False)
    a,b,c,d,z=[t/scale for t in (a,b,c,d,z)]
    value,x,margin=_solve(a,b,c,d,z)
    alt,xb,_=_solve(a-b,0,0,d-c,z)
    left,right=abs(a)+abs(b),abs(c)+abs(d)
    if max(left,right)>=alt:
        alt,xb=max(left,right),float(left>=right)
    return Result(value*scale,alt*scale,x,xb,margin*scale*scale,
                  bool(margin>0 and (b!=0 or c!=0)))


def diamond_distance(first,second):
    """One half of the diamond norm of the difference."""
    return calculate(first,second,.5).assisted


def from_cirq_choi(J,atol=1e-12):
    """Read the unnormalized, output-first 4x4 convention. Reject other shapes."""
    import numpy as np
    J=np.asarray(J,dtype=complex)
    if J.shape!=(4,4) or not np.isfinite(J).all() or not 0<=atol<1:
        raise ValueError("Expected a finite 4x4 Choi matrix")
    p,q=J[2,2].real,J[1,1].real
    z=J[0,3]
    test=np.diag([1-p,q,p,1-q]).astype(complex)
    test[0,3]=z
    test[3,0]=z.conjugate()
    if np.max(np.abs(J-test))>atol:
        raise ValueError("Requires the phase-covariant Choi pattern")
    # Round small Kraus normalization overshoots at the physical endpoints.
    p,q=float(np.clip(p,0,1)),float(np.clip(q,0,1))
    if abs(J[2,2]-p)>atol or abs(J[1,1]-q)>atol:
        raise ValueError('Transition probability out of range')
    return Channel(p,q,complex(z))
