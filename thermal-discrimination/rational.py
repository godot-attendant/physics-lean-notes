"""Exact rational signs and rational intervals for the optimal biases.

Supply a channel as (up, down, real part, imaginary part). Entries can be
fractions.Fraction, int or rational/decimal strings. No third-party imports.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt


@dataclass(frozen=True)
class Certificate:
    assisted: tuple[Q,Q]
    bare: tuple[Q,Q]
    margin: Q
    curvature: Q
    strict: bool
    strict_fixed_interior: bool
    fixed_gap_coefficient: Q


def rational(v):
    if not isinstance(v,(int,str,Q)):
        raise TypeError("Use rational strings or Fraction for exact certificates")
    return Q(v)


def entries(channel):
    up,down,re,im=map(rational,channel)
    if not (0<=up<=1 and 0<=down<=1 and re*re+im*im<=(1-up)*(1-down)):
        raise ValueError("Invalid channel")
    return (1-up,up,down,1-down,re,im)


def _radical(q,bits):
    n=1<<bits
    m=isqrt(q.numerator*n*n//q.denominator)
    lo=Q(m,n)
    return lo,lo if lo*lo==q else Q(m+1,n)


def _value(a,b,c,d,z2,bits):
    A,B,C,D=map(abs,(a,b,c,d))
    if A+B<D+C:
        return _value(d,c,b,a,z2,bits)
    E=A+B
    h=E-D-C
    t=2*(z2-max(0,a*d))-A*h
    if t<=0:
        return (E,E),t/2
    L=A+D+h
    P=A*h*(2*D+h)+L*t
    R=P*P+(2*t+4*A*(D+h)+h*(2*D+h)-L*L)*t*t
    precision=bits+8
    while True:
        lo,hi=_radical(R,precision)
        if P+lo>0:
            left,right=E+t*t/(P+hi),E+t*t/(P+lo)
            if right-left<=Q(1,1<<bits):
                return (left,right),t/2
        precision*=2


def certify(first,second,prior="1/2",bits=96):
    """Absolute interval widths are at most 2**(-bits). Signs are exact."""
    r=rational(prior)
    if not (0<=r<=1 and isinstance(bits,int) and bits>=1):
        raise ValueError("Invalid prior or precision")
    a,b,c,d,re,im=(r*x-(1-r)*y for x,y in zip(entries(first),entries(second)))
    z2=re*re+im*im
    U=max(Q(0),z2-max(0,a*d))
    assisted,margin=_value(a,b,c,d,z2,bits)
    vals,_=_value(a-b,Q(0),Q(0),d-c,z2,bits)
    endpoint=max(abs(a)+abs(b),abs(d)+abs(c))
    bare=tuple(max(endpoint,w) for w in vals)
    active=b!=0 or c!=0
    return Certificate(assisted,bare,margin,U,margin>0 and active,U>0 and active,
                       min(U*U,2*U*(abs(b)+abs(c)))/2)


def fixed_interval(first,second,prior,ground,bits=96):
    """Enclose the assisted bias at a prescribed ground population."""
    r,x=map(rational,(prior,ground))
    if not (0<=r<=1 and 0<=x<=1 and isinstance(bits,int) and bits>=1):
        raise ValueError("Invalid prior, population or precision")
    a,b,c,d,re,im=(r*i-(1-r)*j for i,j in zip(entries(first),entries(second)))
    y=1-x
    s=abs(b)*x+abs(c)*y
    return tuple(s+max(abs(a*x+d*y),v)
                 for v in _radical((a*x-d*y)**2+4*(re*re+im*im)*x*y,bits))
