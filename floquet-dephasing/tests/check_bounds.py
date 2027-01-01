"""Exact small cases and independent LP checks for diagonal dephasing."""
import argparse
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from optimizers import scalar, projectors, discrepancy


def solve_lp(d, shared, scalar_only):
    n = len(d)
    rows, rhs = [], []
    for i, j in combinations(range(n), 2):
        a = np.zeros(n)
        a[i] = a[j] = 1.
        rows.append([float(d[i]**2+d[j]**2)] if scalar_only else a)
        rhs.append(float(shared*(d[i]-d[j])**2))
    a, b = np.asarray(rows), np.asarray(rhs)
    m = np.vstack((a, -a))
    constraints = np.column_stack((m, -np.ones(len(m))))
    solution = linprog(np.r_[np.zeros(a.shape[1]), 1.], constraints, np.r_[b, -b],
                       bounds=(0., None), method='highs', options={
                           'primal_feasibility_tolerance': 1e-9,
                           'dual_feasibility_tolerance': 1e-9})
    if not solution.success:
        raise AssertionError(solution.message)
    return solution.fun


def check(d, s):
    E, p = projectors(d, s)
    H, c = scalar(d, s)
    assert min(p) >= 0 and 0 <= c <= 2*s
    assert discrepancy(d, p, s) == E
    assert discrepancy(d, [c*x*x for x in d], s) == H
    assert E <= H
    if s > 0 and len(d) >= 3:
        assert (H == 0) == (len(set(d)) == 1 or sum(x != 0 for x in d) <= 1)
        assert (E == 0) == (max(d.count(v) for v in set(d)) >= len(d)-1)
    return E, H


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials', type=int, default=350)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    exact = 0
    for n in range(2, 9):
        for d in combinations_with_replacement(range(-2, 3), n):
            check(d, Q(3, 7))
            exact += 1
    rng = np.random.default_rng(2828)
    worst = [0., 0.]
    strict = 0
    active = [0]*4
    for n in range(3, 11):
        for step in range(args.trials):
            d = [Q(int(x), 20) for x in rng.integers(-50, 51, size=n)]
            s = Q(int(rng.integers(1, 17)), 8)
            E, H = check(d, s)
            strict += int(E < H)
            y = sorted(d)
            L, a, b = y[-1]-y[0], y[1]-y[0], y[-2]-y[0]
            cert = [(L**2-a**2-(L-b)**2)/3, b*(L-a)/2,
                    2*(L*(L-a)-(L-b)**2)/5, 2*(L*b-a*a)/5]
            active[cert.index(max(cert))] += 1
            for m, e in enumerate([E, H]):
                lp = solve_lp(d, s, bool(m))
                worst[m] = max(worst[m], abs(float(e)-lp))
                if abs(float(e)-lp) > 2e-8:
                    raise AssertionError((m, d, e, lp))
    result = dict(seed=2828, exact_grid_cases=exact, random_cases=8*args.trials,
                  lp_problems=16*args.trials, active_bounds_first_on_ties=active,
                  strict_improvements=strict, worst_lp_absolute_error=worst,
                  lp_tolerance=2e-8)
    text = json.dumps(result, indent=2, sort_keys=True)+'\n'
    print(text, end='')
    if args.output:
        args.output.write_text(text,encoding='utf8',newline='\n')


if __name__ == '__main__':
    main()
