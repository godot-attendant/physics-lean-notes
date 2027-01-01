"""Exact-arithmetic compatible, callback-based parallel swap acceptance.

Weights b,c,d here are relative to the current state (weight one). Integers,
Fractions and floats work. For rigorous use the caller must certify the
interaction bound and the comparisons against the random variates.
"""


def reserve(a, b, c, d, r):
    if min(a, b, c, d, r) <= 0 or r > 1:
        raise ValueError("Need positive weights and 0 < r <= 1")
    k = 1-r
    return min(min(a, b, c, d)/r, max(min(a, d), min(b, c)),
               b*c/a+k*a, b*c/d+k*d, a*d/b+k*b, a*d/c+k*c)


def marginal_pair(b, c, p, q):
    if min(b, c) <= 0 or max(p, q) > 1 or min(p, q) < 0:
        raise ValueError("Check inputs and rates")
    return p*min(1, b), q*min(1, c)


def interval(b, c, p, q, r, s):
    """No joint energy argument. Returns marginal probabilities and two bounds."""
    if not (0 < r <= 1 and 0 <= s <= min(p, q)*r and p+q <= 1+s):
        raise ValueError("Rates or overlap bound out of range")
    u, v = marginal_pair(b, c, p, q)
    e = min(min(1, b, c)/r, max(1, min(b, c)), b*c+1-r)
    l = max(0, u+v-1, s*(e-(1-r)))
    h = min(u, v, s*e)
    return u, v, l, h


def shared(u, v, l, h):
    return (1-u-v+l, u-h, v-h, l)


def residual(l, h, t):
    return (t-l, h-t, h-t, t-l)


def sample(b, c, p, q, r, s, uniform, opposite):
    """Return bitmask 0/1/2/3. Call opposite() only on the residual branch.

    uniform is a single real draw from [0,1). For rational regressions use
    interval midpoints to partition the unit interval exactly. The guarantee
    requires r*b*c <= opposite() <= b*c/r on every call and non-call.
    """
    if not 0 <= uniform < 1:
        raise ValueError("Expected 0 <= uniform < 1")
    u, v, l, h = interval(b, c, p, q, r, s)
    x = uniform
    for event, mass in enumerate(shared(u, v, l, h)):
        if x < mass:
            return event
        x -= mass
    d = opposite()
    if not r*b*c <= d <= b*c/r:
        raise ValueError("Invalid bound on hidden energy")
    t = s*reserve(1, b, c, d, r)
    for event, mass in enumerate(residual(l, h, t)):
        if x < mass:
            return event
        x -= mass
    raise ArithmeticError("Floating-point ambiguity at an event boundary")
