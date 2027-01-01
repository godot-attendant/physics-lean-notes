"""Falsification checks using adaptive binary trees and independent continuous histories."""
from fractions import Fraction as F
from pathlib import Path
import csv
import itertools
import math
import random

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

rng = random.Random(6928)
out = Path(__file__).resolve().parents[1] / "results"
out.mkdir(exist_ok=True)


def calendar(p):
    a, b, g, U, lag, dwell, R, E, n = p
    c = a*g
    v = min(c, U)
    L = c-v
    W = (b-a)*R-c*lag
    J = E-a*(R+g*lag)
    assert 0 <= J <= W
    K = [F(0)]
    for _ in range(n):
        K.append((W+v*K[-1])/c)
    T = min(K[n], J/L, max(W/c, (W-v*dwell)/L)) if L else (
        K[n] if c*dwell <= W else min(K[n], W/c))
    left = T
    chosen = []
    while left > 0:
        while n and left <= K[n-1]:
            n -= 1
        assert n >= 1
        d = left if c*left <= W else max(dwell, left-K[n-1])
        assert 0 < d <= left and (d == left or d >= dwell)
        assert c*d+L*(left-d) <= W
        chosen.append(d)
        left -= d
        n -= 1
    assert sum(chosen) == T
    return T, chosen


def adaptive_binary(p):
    """Endpoint feasibility only, quiet or full growth chosen independently on each edge.

    No geometric sum, reserve, monotonicity of boundary motion, affine-velocity
    formula, or precommitment is imposed. A mixed-integer switch enables optional
    early termination. All descendants of a finished node may pad with zero time.
    """
    a, b, g, U, lag, dwell, R, E = map(float, p[:-1])
    n = p[-1]
    # A coarse big-M follows by taking the all-quiet path, d <= b R/(a g).
    M = n*b*R/(a*g)+1
    nodes = 2**n-1
    size = 1+3*nodes
    T = np.eye(1, size, 0)[0]
    zero = np.zeros(size)
    integrality = np.zeros(size)
    ub = np.full(size, np.inf)
    A = []
    low = []
    high = []

    def push(u, hi, lo=-np.inf):
        A.append(u)
        high.append(hi)
        low.append(lo)

    def add(i, depth, elapsed, growth, parent):
        d, pos, more = (np.eye(1, size, 1+3*i+j)[0] for j in range(3))
        prev = 0. if i else E
        push(pos-parent-U*d, prev)
        push(parent-pos-U*d, -prev)
        push(pos-b*growth, b*R)
        push(a*(growth+g*d)-pos, -a*(R+g*lag))
        residual = T-elapsed-d
        if depth == n:
            push(residual, 0., 0.)
            ub[3*i+3] = 0
            return
        if dwell:
            integrality[3*i+3] = 1
            ub[3*i+3] = 1
            push(residual-M*more, 0.)
            push(dwell*more-d, 0.)
        else:
            ub[3*i+3] = 0
        for j in (0, 1):
            add(2*i+1+j, depth+1, elapsed+d, growth+j*g*d, pos)
    add(0, 1, zero, zero, zero)
    sol = milp(-T, integrality=integrality, bounds=Bounds(zero, ub),
               constraints=LinearConstraint(A, low, high), options={"mip_rel_gap": 0.0})
    assert sol.success, (p, sol.message)
    return sol.x[0]


def paths(p, cal):
    if not cal:
        return 0
    a, b, g, U, lag, dwell, R0, E0 = p[:-1]
    # A global piecewise linear trajectory. The delayed reports are true samples
    # from this same trajectory. The map v=t+H(t) is inverted on each affine piece.
    stops = [F(0), *itertools.accumulate(cal)]
    knots = sorted(set([*stops, *(t+lag for t in stops)]))
    checked = 0
    for kind in range(5):
        rates = []
        hs = [R0]
        for index, (s, t) in enumerate(zip(knots, knots[1:])):
            if kind <= 1:
                r = g*kind
            elif kind <= 3:
                r = g*((index+kind) % 2)
            else:
                r = g*F(rng.randrange(101), 100)
            rates.append(r)
            hs.append(hs[-1]+r*(t-s))
        vk = [s+h for s, h in zip(knots, hs)]
        E = E0
        for start, d in zip(stops, cal):
            R = hs[knots.index(start)]
            u = min(U, (b*R-E)/d)
            assert 0 <= u <= U
            for index, t in enumerate(knots):
                if not start+lag <= t <= start+lag+d:
                    continue
                y = E+u*(t-start-lag)
                assert a*hs[index] <= y <= b*hs[index]
                w = t+y
                if w <= vk[0]:
                    mass = R0
                else:
                    i = next(i for i in range(len(rates)) if w <= vk[i+1])
                    mass = hs[i]+(w-vk[i])*rates[i]/(1+rates[i])
                x = mass/y
                lower = (g+1/b)/(1+g)
                assert x >= lower > 1
                speed = (1+u)*math.sqrt(1+x)-2/math.sqrt(1+x)
                assert speed >= math.sqrt(1+lower)-2/math.sqrt(1+lower)-1.e-12
                checked += 1
            E += u*d
        assert hs[knots.index(stops[-1])] - a*g*lag/(b-a) <= (
            (b/a)**len(cal)*(R0-a*g*lag/(b-a)))
    return checked


def configurations():
    for n, velocity, spacing, budget, lag in itertools.product(
            range(1, 6), [F(0), F(1, 5), F(1, 2), F(4, 5), F(1), F(6, 5), F(2)],
            [F(0), F(1, 10), F(1, 2), F(1), F(3, 2)],
            [F(0), F(1, 2), F(1)], [F(0), F(1, 3)]):
        a, b = map(F, rng.choice([("0.8", "0.9"), ("0.7", "0.98"), ("0.6", "0.8")]))
        g = rng.choice([F(1, 4), F(1, 2), F(1, 8)])
        R = F(rng.choice([4, 8, 10, 12]))
        U = velocity*a*g
        latency = lag*(b-a)*R/(a*g)
        W = (b-a)*R-a*g*latency
        yield a, b, g, U, latency, spacing*W/(a*g), R, a*(R+g*latency)+budget*W, n
    for n in range(1, 6):
        yield F(4, 5), F(9, 10), F(1, 4), F(1, 10), F(1), F(1), F(10), F(9), n
        yield F(4, 5), F(9, 10), F(1, 4), F(1, 4), F(5), F(1), F(10), F(9), n


def main():
    worst = count = positive = vertices = 0
    with (out / "capacities.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["alpha", "beta", "rate", "speed", "lag", "dwell", "R", "E",
                         "N", "exact", "calendar", "tree", "vertices"])
        for p in configurations():
            T, cal = calendar(p)
            sol = adaptive_binary(p)
            gap = abs(float(T)-sol)
            assert gap < 2e-6, (p, T, sol)
            checks = paths(p, cal)
            count += 1
            positive += int(T > 0)
            vertices += checks
            worst = max(worst, gap)
            writer.writerow([*p, T, " ".join(map(str, cal)), f"{sol:.7f}", checks])
    print("trees", count, "positive", positive, "speed checks", vertices, "max discrepancy", worst)


if __name__ == "__main__":
    main()
