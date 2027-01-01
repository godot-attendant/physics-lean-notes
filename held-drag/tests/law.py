"""Closed formulas for an exchange block. All arrays have Cartesian components."""
from math import isqrt, sqrt
from fractions import Fraction as F

def schedule(n):
    """Old increment minus target is multiplied by each returned coefficient."""
    if n < 3:
        raise ValueError("Restoring position, velocity and the outgoing cache needs n >= 3")
    total = n*(n-1)//2
    j = (isqrt(1+4*total)-1)//2
    if j*(j+1) < total:
        j += 1
    den = j*(j-1)+(n-j-1)*(n-j)
    peak = F(j, den)
    center = F(j*j-total, den)
    return j, peak, [-peak]*(j-1) + [center] + [peak]*(n-j-1) + [F(0)]

def margin(n, r, a, b):
    """n steps, mass fraction r, inverse spectral interval [a-b, a+b]."""
    if not (0 < r <= .5 and n >= 1 and 0 <= b < a):
        raise ValueError("bad physical parameters")
    if not (r < a and n < 2*(a+r)):
        raise ValueError("the center system must be strictly stable")
    pivot = max(sqrt(a*r), n/4)
    squared = (a+r-2*pivot)*(a+r+2*pivot-n)
    c = 1 - n/(2*pivot)
    return squared-b*b, c

def unprimed_limit(body_mass, fluid_mass, dt, longest):
    """Upper bound on the principal eigenvalue of force per unit slip."""
    if min(body_mass, fluid_mass, dt) <= 0 or longest < 1:
        raise ValueError("positive masses and time step, at least one substep")
    return 2/(dt*((longest+1)/body_mass+longest/fluid_mass))

def rotating(k):
    """Compute the test matrix exactly using a double-angle recurrence."""
    u, v = F(35, 1), F(-12, 1)
    for _ in range(k):
        u, v = (-3*u - 4*v)/5, (4*u - 3*v)/5
    return [[F(5,224)*(51+u), F(5,224)*v],
            [F(5,224)*v, F(5,224)*(51-u)]]
