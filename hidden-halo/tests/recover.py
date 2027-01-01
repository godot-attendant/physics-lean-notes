"""Exact intrinsic luminosity bounds. Python standard library only.

Inputs are normalized radii and *square roots* of densities. Give exact
rationals, decimal strings, or integers. Floats use their printed values.
No tolerance, physical prior, or uncertainty model is silently introduced.
"""
from dataclasses import dataclass
from fractions import Fraction as F
import argparse
import json


def rat(x):
    return x if isinstance(x, F) else F(str(x))


@dataclass(frozen=True)
class Shell:
    outer: F
    root: F
    u: F
    k: F

    @property
    def base_mass(self):
        return self.outer**3*self.root**2*(1+(2*self.k**3-3*self.k**2)*self.u**3)

    @property
    def base_light(self):
        return self.outer**3*self.root**4*(1+(3*self.k**4-4*self.k**3)*self.u**3)

    @property
    def scale(self):
        return self.outer**3*self.root**2*(1-(self.k*self.u)**3)

    @property
    def capacity(self):
        return self.scale*(2-2/self.k)

    def gain(self, excess, high):
        """Additional light above the minimum-mass configuration."""
        if not 0 <= excess <= self.capacity:
            raise ValueError("mass outside the shell interval")
        if not excess:
            return F(0)
        if high:
            return 2*self.root**2*self.k*excess
        return 4*self.root**2*excess/(2-excess/self.scale)

    def breaks(self, excess, high):
        """Normalized radii where the analytic density formula changes."""
        k,u = self.k,self.u
        if not self.capacity:
            return [float(u),1.]
        if high:
            b = float((k*u)**3+(1-(k*u)**3)*excess/self.capacity)**(1/3)
            return [float(u), b/float(k), b, 1.]
        a = 1-excess/(2*self.scale)
        return [float(u),float(k*u*a),float(a),1.]

    def density(self, x, excess, high):
        """Floating evaluation in shell coordinates u < x <= 1."""
        if not float(self.u) < x <= 1.:
            raise ValueError("use local coordinates in (u,1]")
        bottom = max(1.,(float(self.k*self.u)/x)**2)
        top = min(float(self.k)**2,1/x**2)
        if not self.capacity:
            y = bottom
        elif high:
            b = self.breaks(excess,True)[-2]
            y = (b/x)**2
        else:
            y = 1/(1-float(excess/(2*self.scale)))**2
        return float(self.root)**2*min(top,max(bottom,y))


@dataclass(frozen=True)
class Result:
    shells: tuple
    mass_interval: tuple
    mass: F | None
    low_alloc: tuple
    high_alloc: tuple
    low: F
    high: F

    @property
    def estimate(self):
        return 2*self.low*self.high/(self.low+self.high)

    @property
    def risk(self):
        return (self.high-self.low)/(self.high+self.low)


def cells(cap, samples=()):
    cap = rat(cap)
    if cap < 1:
        raise ValueError("cap root L must be at least one")
    data = {F(1): F(1)}
    for x,y in samples:
        x,y = rat(x),rat(y)
        if not 0 < x <= 1 or not 1 <= y <= cap:
            raise ValueError("sample outside the problem domain")
        if data.setdefault(x,y) != y:
            raise ValueError("conflicting measurements")
    outer,root = F(1),F(1)
    shells = []
    for x,y in sorted(data.items(),reverse=True)[1:]+[(F(0),cap)]:
        u,k = x/outer,y/root
        if k < 1 or k*u > 1:
            raise ValueError("data violate a slope inequality")
        shells.append(Shell(outer,root,u,k))
        outer,root = x,y
    return tuple(shells)


def recover(cap,samples=(),mass=None):
    """For unknown mass use the unconditional endpoints and mass=None."""
    shells = cells(cap,samples)
    lo = sum(s.base_mass for s in shells)
    hi = lo+sum(s.capacity for s in shells)
    if mass is not None:
        mass = rat(mass)
        if not lo <= mass <= hi:
            raise ValueError(f"mass must be in [{lo}, {hi}]")
    def fill(high):
        left = ((hi if high else lo) if mass is None else mass)-lo
        order = range(len(shells))
        values = [F(0)]*len(shells)
        for i in reversed(order) if high else order:
            alloc = min(shells[i].capacity,left)
            values[i] = alloc
            left -= alloc
        assert left==0
        return tuple(values),sum(s.base_light+s.gain(x,high)
                                  for s,x in zip(shells,values))
    a,q = fill(False)
    b,r = fill(True)
    assert 1 <= q <= r
    return Result(shells,(lo,hi),mass,a,b,q,r)


def step_cube(tolerance):
    t = rat(tolerance)
    if not 0 < t < 1:
        raise ValueError("require 0 < tolerance < 1")
    return ((1-t)**2*(2+t)/((1+t)**2*(2-t)))**2


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cap",required=True,help="square root of the density cap")
    p.add_argument("--mass",help="normalized total mass, omit if unmeasured")
    p.add_argument("--sample",nargs=2,action="append",default=[],
                   metavar=("RADIUS","SQRT_DENSITY"))
    a=p.parse_args()
    v=recover(a.cap,a.sample,a.mass)
    print(json.dumps({k: {"fraction":str(x),"value":float(x)} for k,x in zip(
        ("mass_min","mass_max","light_min","light_max","estimate","worst_relative"),
        (*v.mass_interval,v.low,v.high,v.estimate,v.risk))},indent=2))
