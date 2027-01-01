"""Two independent numerical references. Units before kpc to cm conversion."""
from math import pi, sqrt, asin, sin, cos, exp, log, fsum
from scipy.integrate import quad
from scipy.optimize import brentq
import numpy as np
import mpmath as mp


def sky_weight_moment(R, d, b, a, power):
    """Normalized spherical integral in excess of a unit background."""
    with mp.workdps(60):
        e, a, b = mp.mpf(R)/d, mp.mpf(a), mp.mpf(b)
        if b == a:
            return 0.
        assert 0 < a < b <= 1 and 0 < e < .5
        total = mp.mpf(0)
        for j in range(120):
            m = 3 + 2*j
            k = m - 2*power
            plateau = ((b/a)**(2*power)-1)*a**m/m
            wing = b**(2*power)*(b**k-a**k)/k - (b**m-a**m)/m
            term = 3 * (plateau+wing) * e**(2*j)/(2*j+1)
            total += term
            if j >= 1 and abs(term) < mp.mpf("1e-48")*total:
                return float(total)
        raise RuntimeError("series did not converge")


def tail(angle, y, power):
    """Integral from s = y*cot(angle) to infinity of (s^2+y^2)^(-power)."""
    if power == 1:
        return angle/y
    if angle < .02:
        z = angle**2
        return (angle/y)**3*(1/3+z*(-1/15+z*(2/315+z*(-1/2835+z*2/155925))))
    return (angle-sin(angle)*cos(angle))/(2*y**3)


def rays(R, d, b, a, power):
    """Integrate explicit chords with the exact observer solid angle."""
    if b == a:
        return 0.
    e = R/d
    def line(y):
        top = sqrt(max(0., b*b-y*y))
        inner = sqrt(max(0., a*a-y*y))
        left = pi/2 if y >= a else asin(y/a)
        right = asin(min(1.,y/b))
        wing = b**(2*power)*(tail(left,y,power)-tail(right,y,power))
        excess = (b/a)**(2*power)*inner+wing-top
        return 3*y*excess/sqrt(1-(e*y)**2)
    z = log(b/a)
    def core(t):
        return line(a*sin(t))*a*cos(t)
    def wing(t):
        y = a*exp(z*sin(t)**2)
        return line(y)*y*z*sin(2*t)
    return fsum(quad(g,0,pi/2,epsrel=1e-12,epsabs=1e-12,limit=140)[0]
                for g in (core,wing))


def square(d, rmax, half_angle, nodes=48):
    """Constant halo column through the TAN square, weighted by solid angle."""
    x,w = np.polynomial.legendre.leggauss(nodes)
    h = half_angle
    r2 = h*h*(x[:,None]**2+x[None,:]**2)
    los = 2*np.sqrt(rmax**2-d**2*r2/(1+r2))
    return float(h*h*np.sum(los*(w[:,None]*w[None,:])/(1+r2)**1.5))


def profiles(R,d,L=1000.):
    """The endpoint profiles share the unit exterior."""
    goal = sky_weight_moment(R,d,1.,.5,1)
    def dense(B):
        return B, B/L
    B = (.5/(1-1/L))**(1/3)
    def mismatch(b):
        return sky_weight_moment(R,d,*dense(b),1)-goal
    bD = brentq(mismatch,.01,1.,xtol=1e-15)
    return {"flat":(1.,1.), "low":(1.,.5), "high":dense(B), "Dmatched":dense(bD)}
