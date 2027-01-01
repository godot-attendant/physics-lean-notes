"""Exact two-root toy problem and coverage at a local/wide mesh boundary.

Run from the study directory with Python 3.10+. No CP2K build is needed.
Newton's center is set to the exact local root here. The companion CSV
records the actual centers and flags from the isolated Fortran tests.
"""
import csv
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RADIUS = Q(3, 2)
STEP = Q(1, 100)


def inspect(row):
    e0, shift, d, w = (Q(row[k]) for k in ("base", "phase", "separation", "w0"))
    e1 = e0+d
    pole = e0+w*d
    ref = e0+(1-w)*d
    amplitude = w*(1-w)*d*d
    for e, z in [(e0, w), (e1, 1-w)]:
        assert e - ref == amplitude/(e-pole)
        assert 1/(1+amplitude/(e-pole)**2) == z
    start = e0+shift
    lo = min(start, e0)-8
    hi = max(start, e0)+5
    k = (e1-lo)//STEP
    left, right = lo+k*STEP, lo+(k+1)*STEP
    assert left < e1 < right
    midpoint = (left+right)/2
    included = (0 <= k <= (hi-lo)//STEP and abs(midpoint-e0) >= RADIUS)
    desired = (lo < e1 < hi and abs(e1-e0) > RADIUS)
    assert w < Q(1, 2)
    assert (int(included), int(desired)) == (int(row["original"]), int(row["clipped"]))
    assert abs(Q(row["center"])-e0) < Q(1, 100000)
    return (left, right, midpoint, included, desired)


def main():
    with (ROOT / "results/examples.csv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 16
    for i in range(4):
        block = [r for r in rows if int(r["case"]) == i]
        assert sorted(int(r["fit"]) for r in block) == [0, 1, 2, 3]
        outcomes = {inspect(r) for r in block}
        (left, right, middle, before, after), = outcomes
        print(block[0]["kind"], f"[{float(left):.3f}, {float(right):.3f}]",
              f"midpoint {float(middle):.3f}", int(before), "->", int(after))


if __name__ == "__main__":
    main()
