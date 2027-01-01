"""Independent monomial-basis linear programs at fixed candidate locations."""
from itertools import product
from pathlib import Path
import argparse
import json
import numpy as np
import scipy
from scipy.optimize import linprog


def test(k, d):
    g = np.polynomial.legendre.leggauss(k+1)[0]
    l = np.linspace(-1, 1, k+1)
    pts = np.array([x for i in range(d) for x in product(
        *(l if j == i else g for j in range(d)))])
    exps = np.array(list(product(range(k+1), repeat=d)))
    basis = lambda x: np.prod(np.asarray(x) ** exps, axis=1)
    V = np.array([basis(x) for x in pts])
    A = np.vstack([V, -V])
    C = (3**.5 if k == 1 else 7/3)**(d-1)
    rng = np.random.default_rng(979712+d*108+k)
    corners = list(product([-1., 1.], repeat=d))
    targets = np.concatenate([corners, rng.uniform(-1, 1, size=(96, d))])
    top = []
    for x in targets:
        res = linprog(-basis(x), A_ub=A, b_ub=np.ones(len(A)),
                      bounds=(None, None), method="highs")
        assert res.success and -res.fun < C+1.e-8
        top.append(-res.fun)
    assert max(abs(np.asarray(top[:2**d])-C)) < 1.e-9
    max_mode = 0.
    for v in corners:
        val = np.prod((1+pts*np.array(v))/2, axis=1)
        max_mode = max(max_mode, float(max(val)))
    assert max_mode*10/9 < 1
    return dict(degree=k, dimension=d, nodes=len(pts), count=len(top),
                unique_nodes=len(np.unique(pts, axis=0)), rank=int(np.linalg.matrix_rank(V)),
                peak=max(top), predicted=C, phase_max=(1+C)/2,
                largest_corner_mode=max_mode, corner_diff=float(max(abs(np.asarray(top[:2**d])-C))))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--save", type=Path)
    args = p.parse_args()
    rec = {"scipy": scipy.__version__, "numpy": np.__version__,
           "trials": [test(k, d) for k in [1, 2] for d in [2, 3]]}
    msg = json.dumps(rec, indent=2)+"\n"
    print(msg, end="")
    if args.save:
        args.save.parent.mkdir(parents=True, exist_ok=True)
        args.save.write_bytes(msg.encode())
