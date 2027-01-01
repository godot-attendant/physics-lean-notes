"""Exact-arithmetic optimizers for twice the coherence decay rate.

Use integers or fractions.Fraction as input. Subtracting the smallest
eigenvalue is valid for the independent-projector problem only.
"""
from fractions import Fraction as Q
from itertools import combinations


def scalar(diagonal, strength=1):
    d = list(map(Q, diagonal))
    s = Q(strength)
    if s < 0:
        raise ValueError('negative strength')
    pairs = [(x*x+y*y, s*(x-y)**2) for x, y in combinations(d, 2) if x or y]
    if not pairs:
        return Q(0), Q(0)
    # Upper envelope over ordered pairs. Negative single contrasts cannot win.
    error, c = max(((b*u-a*v)/(a+u), (b+v)/(a+u))
                   for a, b in pairs for u, v in pairs)
    return error, c


def projectors(diagonal, strength=1):
    d = list(map(Q, diagonal))
    s = Q(strength)
    if s < 0:
        raise ValueError('negative strength')
    if len(d) < 2:
        return Q(0), [Q(0)]*len(d)
    if len(d) == 2:
        return Q(0), [Q(0), s*(d[1]-d[0])**2]
    order = sorted(range(len(d)), key=d.__getitem__)
    # The extreme labels remain distinct even in a tie.
    x = [d[k]-d[order[0]] for k in order]
    L, a, b = x[-1], x[1], x[-2]
    e = max((L*L-a*a-(L-b)**2)/3, b*(L-a)/2,
            2*(L*(L-a)-(L-b)**2)/5, 2*(L*b-a*a)/5)
    u = min(L*L-e, e+a*a, e/2+L*a)
    v = L*L-e-u
    middle = [min(e/2, e+t*t-u, e+(L-t)**2-v) for t in x[1:-1]]
    p = [Q(0)]*len(d)
    for i, val in zip(order, [u, *middle, v]):
        p[i] = s*val
    return s*e, p


def discrepancy(diagonal, rates, strength=1):
    d = list(map(Q, diagonal))
    s = Q(strength)
    return max((abs(rates[i]+rates[j]-s*(d[i]-d[j])**2)
                for i, j in combinations(range(len(d)), 2)), default=Q(0))
