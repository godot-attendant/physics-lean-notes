"""Exact, dependency-free check of the fixed-angle rectangle at (4, 1).

The two first differences are taken in storage order on each signed ring.
Reflecting a radial face switches low and high. At a fixed angle of zero the
azimuthal contribution vanishes for every positive mode.
"""
from fractions import Fraction as Q


def shape(x):
    """Centered quadratic particle shape at unit grid spacing."""
    u = abs(x)
    if u <= Q(1, 2):
        return Q(3, 4) - u*u
    return max(Q(3, 2) - u, Q(0)) ** 2 / 2


def step(start, end, a, b):
    (x, r), (xx, rr) = start, end
    x0, x1 = shape(x - 4), shape(xx - 4)
    def signed(ring):
        y0, y1 = shape(r - ring), shape(rr - ring)
        dq = x1*y1 - x0*y0
        dl = -(x1-x0)*(y0+y1)/2
        dr = -(x0+x1)*(y1-y0)/2
        assert dq + dl + dr == 0
        return dq, dl, dr
    dp, lp, rp = signed(1)
    dm, lm, rm = signed(-1)
    return dp + a*dm, lp + a*lm, rp - b*rm


def check(corners, a, b):
    terms = [step(left, right, a, b)
             for left, right in zip(corners, corners[1:]+corners[:1])]
    assert sum(t[0] for t in terms) == 0
    return [sum(t) for t in terms]


def main():
    x, y, u, v = Q(4), Q(17, 4), Q(1, 4), Q(5, 8)
    loop = [(x, u), (x, v), (y, v), (y, u)]
    values = check(loop, -1, -1)
    assert values == [Q(3, 64), 0, -Q(11, 256), 0]
    for a in (-1, 0, 1, Q(1, 3)):
        for b in (-1, 0, 1, Q(1, 3)):
            assert sum(check(loop, a, b)) == -(a + b)/Q(512)
            assert sum(check(loop[::-1], a, b)) == (a + b)/Q(512)
    print("steps", *values)
    print("sum", sum(values))
    print("reversed", sum(check(loop[::-1], -1, -1)))
    print("opposite radial coefficient", sum(check(loop, -1, 1)))


if __name__ == "__main__":
    main()
