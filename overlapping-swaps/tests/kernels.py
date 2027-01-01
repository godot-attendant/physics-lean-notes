"""Primal mass LPs, a shortest-path dual check, and finite synchronous simulations."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from collections import defaultdict
import argparse
import json
import math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import shortest_path
import scipy
import sampler


def lattice(r, n, p, q, calibrate):
    levels = range(-n, n+1)
    keys = [k for k in product(levels, repeat=4) if abs(k[0]+k[3]-k[1]-k[2]) <= 1]
    W = np.array([[float(r**i) for i in key] for key in keys])
    N = len(keys)
    U = np.minimum(W, W[:, [1, 0, 3, 2]])*float(p)
    V = np.minimum(W, W[:, [2, 3, 0, 1]])*float(q)
    low = np.maximum(0., (U+V-W).max(axis=1))
    high = np.minimum(U, V).min(axis=1)
    calibrated = np.array([k[0]+k[3] == k[1]+k[2] for k in keys])
    if calibrate:
        val = float(p*q)*W[calibrated].min(axis=1)
        assert (low[calibrated] <= val+1e-12).all() and (high[calibrated] >= val-1e-12).all()
        low[calibrated] = val
        high[calibrated] = val
    assert (low <= high+1e-12).all()
    high = np.maximum(low, high)
    edges = []
    for j in range(4):
        groups = defaultdict(list)
        for i, key in enumerate(keys):
            groups[key[:j]+key[j+1:]].append(i)
        for group in groups.values():
            edges += [(a, b, W[a, 3-j]) for a in group for b in group if a != b]
    rows, cols, costs = map(np.array, zip(*edges))
    # A directed path i -> j costs the sum of the visible current weights.
    cart = coo_matrix((costs, (rows, cols)), shape=(N, N)).tocsr()
    dist, pred = shortest_path(cart, return_predecessors=True)
    np.fill_diagonal(dist, np.inf)
    gap = 2*(low[None, :]-high[:, None])/dist
    x, y = np.unravel_index(np.argmax(gap), gap.shape)
    q_dual = max(0., gap[x, y])
    # A separate LP uses only edge constraints and flux intervals.
    A = coo_matrix((np.concatenate((-2*np.ones(len(rows)), 2*np.ones(len(rows)), -costs)),
          (np.tile(np.arange(len(rows)), 3), np.concatenate((rows, cols, np.full(len(rows), N))))),
          shape=(len(rows), N+1)).tocsr()
    ans = linprog(np.r_[np.zeros(N), 1.], A_ub=A, b_ub=np.zeros(len(rows)),
                  bounds=list(zip(low, high))+[(0., 1.)], method="highs")
    assert ans.success, ans.message
    assert abs(q_dual-ans.fun) < 1.e-8, (q_dual, ans.fun)
    core = 2*float(p*q)*(1-float(r))/(1+float(r)) if calibrate else 0.
    assert q_dual >= core-2e-12
    witness = [int(y)]
    while witness[-1] != x:
        witness.append(int(pred[x, witness[-1]]))
        assert 0 <= witness[-1] < N
    witness.reverse()

    def bounds(k):
        a = [r**t for t in k]
        if calibrate and k[0]+k[3] == k[1]+k[2]:
            return (p*q*min(a),)*2
        return max(F(0), max(p*min(a[i], a[i ^ 1])+q*min(a[i], a[i ^ 2])-a[i]
                             for i in range(4))), min(p, q)*min(a)

    chain = [keys[j] for j in witness]
    cost = F(0)
    for a, b in zip(chain, chain[1:]):
        (j,) = [j for j in range(4) if a[j] != b[j]]
        cost += r**a[3-j]
    exact = max(F(0), 2*(bounds(chain[-1])[0]-bounds(chain[0])[1])/cost)
    assert abs(float(exact)-ans.fun) < 1e-8
    return {"r": str(r), "n": n, "p": str(p), "q": str(q), "calibrated": calibrate,
            "vertices": N, "edges": len(rows), "witness": chain, "lower": str(exact),
            "lp_gap": float(abs(float(exact)-ans.fun)), "LP": float(ans.fun)}


def lattices():
    return [lattice(r, n, p, q, mode)
            for r in (F(1, 4), F(1, 2), F(2, 3), F(4, 5), F(9, 10))
            for n in (1, 2, 3)
            for p, q, mode in ((F(2, 5), F(1, 2), True),
                               (1/(2-r), 1/(2-r), True),
                               (1/(2-r), 1/(2-r), False))]


def raw_lp(w, p, q, reversible):
    """All 16 outgoing masses. No use of the four-scalar reduction."""
    I = np.arange(4)
    U = p*np.minimum(w, w[I ^ 1])
    V = q*np.minimum(w, w[I ^ 2])
    T = np.eye(16).reshape((4, 4, 16))
    lhs = [*T.sum(axis=1), *T.sum(axis=0), *(T[I, I ^ 1]+T[I, I ^ 3]),
           *(T[I, I ^ 2]+T[I, I ^ 3])]
    rhs = [*w, *w, *U, *V]
    if reversible:
        for i in I:
            for j in range(i):
                lhs.append(T[i, j]-T[j, i])
                rhs.append(0.)
    ans = linprog(-T[I, I ^ 3].sum(axis=0), A_eq=lhs, b_eq=rhs, method="highs")
    assert ans.status in [0, 2], ans.message
    low, high = np.maximum(0., U+V-w), np.minimum(U, V)
    if reversible:
        feasible = max(low) <= min(high)+1e-12
        best = 4*min(high)
    else:
        bound = min(high[0]+high[3], high[1]+high[2])
        feasible = max(low[0]+low[3], low[1]+low[2]) <= bound+1e-12
        best = 2*bound
    assert feasible == ans.success, (w, p, q, reversible, low, high, ans.message)
    error = abs(-ans.fun-best) if feasible else 0.
    assert error < 2e-8
    return bool(feasible), float(error)


def compare_lp():
    rng = np.random.default_rng(57102)
    counts = [0, 0, 0]
    total, worst = 0, 0.
    for i in range(960):
        if i < 480:
            w = np.exp(rng.uniform(-2.5, 2.5, 4))
            p, q = rng.uniform(.2, 1., 2)
        else:
            r = rng.uniform(.04, .92)
            w = np.array([1., 1., 1., r])
            p = q = (1/(2-r) if i%2 else (1+r)/2) + [0., -1e-5, 1e-5][i%3]
        good, a = raw_lp(w, p, q, False)
        db, b = raw_lp(w, p, q, True)
        assert good or not db
        counts[int(good)+int(db)] += 1
        worst = max(worst, a, b)
        total += 2
    return {"solves": total, "neither": counts[0], "global_only": counts[1],
            "both": counts[2], "max_traffic_error": worst}


def rational_test():
    N, segments, calls = 0, 0, 0
    for r in map(F, ["1/13", "1/4", "1/2", "2/3", "4/5", "19/20", "1"]):
        for q in [F(1, 11), F(1, 3), 1/(2-r)]:
            p = 1-q+q*r
            assert p >= q
            s = q*r
            values = [F(1, 9), r*r, r, F(1, 2), F(1), 1/r, F(11, 10), F(4), F(13)]
            ratios = [r, (1+r)/2, F(1), 2/(1+r), 1/r]
            for b, c in product(values, repeat=2):
                u, v, l, h = sampler.interval(b, c, p, q, r, s)
                assert 0 <= 2*(h-l) <= 2*s*(1-r)
                for rat in ratios:
                    d = rat*b*c
                    t = s*sampler.reserve(1, b, c, d, r)
                    assert l <= t <= h
                    expected = [1-u-v+t, u-t, v-t, t]
                    tally = [F(0)]*4
                    start, queried = F(0), F(0)
                    for j, mass in enumerate(sampler.shared(u, v, l, h)+sampler.residual(l, h, t)):
                        assert mass >= 0
                        if not mass:
                            continue
                        logs = []
                        def opposite():
                            logs.append(True)
                            return d
                        result = sampler.sample(b, c, p, q, r, s, start+mass/2, opposite)
                        assert result == j%4 and len(logs) == int(j >= 4)
                        tally[result] += mass
                        queried += len(logs)*mass
                        start += mass
                        calls += len(logs)
                        segments += 1
                    assert start == 1 and tally == expected and queried == 2*(h-l)
                    N += 1
            for d in [r**2, F(1)]:
                u, v, l, h = sampler.interval(F(1), r, p, q, r, s)
                assert h-l == s*(1-r)
                assert s*sampler.reserve(F(1), F(1), r, d, r) == (l if d != 1 else h)
    return {"rational_rows": N, "intervals": segments, "joint_callbacks": calls}


def synchronous(n, E, p):
    states = 1 << n
    w = np.exp(-E)
    w /= w.sum()
    f = np.arange(states)
    P = np.ones((states, states))
    for i in range(n):
        a = p[i]*np.minimum(1., w[f ^ (1 << i)]/w)
        change = ((f[:, None] ^ f[None, :]) & (1 << i)) != 0
        P *= np.where(change, a[:, None], 1.-a[:, None])
    assert np.max(abs(P.sum(axis=1)-1)) < 1e-13
    diff = w@P-w
    return float(diff@E), float(np.linalg.norm(diff, 1)/2)


def heating():
    rng = np.random.default_rng(1665)
    checks = []
    for n in range(2, 10):
        f = np.arange(1 << n)
        X = ((f[:, None] >> np.arange(n)[None, :]) & 1).astype(float)
        for j in range(32):
            p = rng.uniform(.1, 1., n)
            T = np.tril(rng.normal(0., .5, (n, n)), -1)
            if j == 0:
                p[:] = 1.
            field = X@rng.normal(size=n)
            e, tv = synchronous(n, field, p)
            assert max(abs(e), tv) < 1e-13
            E = (X@T*X).sum(axis=1)+field
            heat, tv = synchronous(n, E, p)
            assert heat > 0 and tv > 0
            checks.append(heat)
    odd = np.array([x.bit_count()%2 for x in range(8)])
    records = []
    for t in [.25, .5, .75]:
        diff, tv = synchronous(3, -math.log(t)*odd, np.ones(3))
        exact = -math.log(t)*2*t*(1-t)*(1-2*t)/(1+t)
        assert abs(diff-exact) < 1.e-14
        assert (tv < 1e-14) == (t == .5)
        records.append({"ratio": t, "drift": diff, "tv": tv})
    return {"n_min": 2, "n_max": 9, "coupled": len(checks), "product": len(checks),
            "min_heating": min(checks), "three_body": records}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    out = {"scipy": scipy.__version__, "numpy": np.__version__,
           "sampler": rational_test(), "LP": compare_lp(), "heat": heating()}
    runs = lattices()
    out["path"] = {"solves": len(runs), "max_error": max(r["lp_gap"] for r in runs),
                   "total_vertices": sum(r["vertices"] for r in runs)}
    for t in runs:
        if not t["calibrated"]:
            assert F(t["lower"]) == 2*F(t["q"])*F(t["r"])*(1-F(t["r"]))
    print(json.dumps(out, indent=2, sort_keys=True))
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)
        for file, rec in [("kernels", out), ("lattices", runs)]:
            (args.save/(file+".json")).write_bytes(
                (json.dumps(rec, indent=2, sort_keys=True)+"\n").encode())
