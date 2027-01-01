"""Exact primal and dual witnesses for the generalized damping check.

This is a standalone arithmetic check. It needs Python's standard library.
The longer Lean proof in Probe/Fixture.lean uses a different route.
"""
from fractions import Fraction as Q


def certificate():
    # p is ground-state population. u and v are the two survival amplitudes.
    p, u, v = Q(3, 4), Q(2, 5), Q(3, 10)
    g, h = 1 - u*u, 1 - v*v
    assert (g, h) == (Q(21, 25), Q(91, 100))

    # Unnormalized Choi matrix, output first. Only 00 and 11 are coupled.
    a, b, z = (1-p)*(h-g), p*(h-g), u-v
    diag = (a, -b, -a, b)
    top = Q(1453, 10400)
    dual = tuple(Q(n, 10400) for n in (1271, 546, 182, 907))
    corner = Q(413, 10400)
    assert dual[0] + dual[2] == dual[1] + dual[3] == top

    # Each Y +/- J has two scalar blocks and a rank-one PSD corner block.
    for sign in (-1, 1):
        entries = [y + sign*j for y, j in zip(dual, diag)]
        assert min(entries) >= 0
        assert entries[0]*entries[3] == (corner + sign*z)**2

    # The Schmidt probe gives the same value. The mixed block has
    # negative determinant, so its trace norm is the eigenvalue gap.
    x, y = Q(19, 52), Q(33, 52)
    assert x+y == 1 and min(x, y) > 0 and a*b < z*z
    gap_squared = (a*x-b*y)**2 + 4*z*z*x*y
    assert gap_squared == Q(1, 100)
    assert a*x + b*y + Q(1, 10) == top
    # The usual maximally entangled probe is strictly suboptimal.
    s = (a+b)/2
    assert top > s and (top-s)**2 > (a-b)**2/4 + z*z
    return top


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions. Run without -O.")
    print("Diamond norm of the difference =", certificate())
