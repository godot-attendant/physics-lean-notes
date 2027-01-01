"""Actual LAMMPS run-0 checks and an independent shared-density calculation."""
from pathlib import Path
import argparse
import hashlib
import json
import math
import tempfile

import lammps
import numpy as np


def synthetic(path, E):
    """Setfl values for the construction in the paper. Energies are in eV."""
    a, b, c, d = E
    dx, dy, J = b-a, c-a, (a+d)-(b+c)
    grid = np.arange(12, dtype=float)
    with path.open("w", encoding="ascii", newline="\n") as f:
        def line(*items):
            print(*items, file=f)
        line("DATE: 2027-01-01 UNITS: metal")
        line("Synthetic three-species interaction. Energy check only.")
        line("No dynamics or material calibration.")
        line("3 A B X")
        line("12 1 12 1 6")
        for i in (1, 2, 3):
            line(i, "1.0 1.0 FCC")
            line(*(a+0.5*J*(grid-2)*(grid-3) if i == 3 else 0*grid))
            line(*((i if i < 3 else 0) + 0*grid))
        for i in (1, 2, 3):
            for j in range(1, i+1):
                table = 0*grid
                if (i, j) == (3, 2):
                    table[4], table[5] = 4*dx, 5*dy
                line(*table)


def cell(lmp, path, elements, points, types):
    lmp.commands_string("""
clear
units metal
atom_style atomic
atom_modify map array sort 0 0.0
boundary f f f
region cell block -40 40 -40 40 -40 40
create_box {} cell
""".format(len(elements)))
    lmp.commands_string("\n".join(
        f"create_atoms {int(t)} single {x:.15g} {y:.15g} {z:.15g} units box"
        for (x, y, z), t in zip(points, types)))
    lmp.commands_string(f"""
pair_style eam/alloy
pair_coeff * * "{path.resolve().as_posix()}" {' '.join(elements)}
neighbor 0.3 bin
thermo 10000
thermo_modify norm no
""")


def energies(lmp, types, swaps):
    rows = []
    for i, j in ((0, 0), (1, 0), (0, 1), (1, 1)):
        commands = []
        for (a, b), turn in zip(swaps, (i, j)):
            u, v = (b, a) if turn else (a, b)
            commands += [f"set atom {a+1} type {int(types[u])}",
                         f"set atom {b+1} type {int(types[v])}"]
        lmp.commands_string("\n".join(commands+["run 0 post no"]))
        rows.append(lmp.get_thermo("pe"))
    return np.array(rows)


def five(x, y):
    return np.array([[0, 0, 0], [x, 0, 0], [15, 0, 0],
                     [-y, 0, 0], [-15, 0, 0]], dtype=float)


def synthetic_suite(lmp, path):
    points = five(4., 5.)
    types = [3, 1, 2, 1, 2]
    rng = np.random.default_rng(39629)
    errs = []
    for E in np.vstack([[0., 0., 0., math.log(2)], [1., 2., 3., 4.],
                        rng.uniform(-2., 2., size=(62, 4))]):
        synthetic(path, E)
        cell(lmp, path, ["A", "B", "X"], points, types)
        obs = energies(lmp, types, [(1, 2), (3, 4)])
        errs.append(float(np.max(abs(E-obs))))
    assert max(errs) < 1e-12
    return {"squares": len(errs), "worst_energy_error_eV": max(errs)}


class Table:
    """LAMMPS EAM cubic in the dimensionless coordinate on each cell."""
    def __init__(self, y, h):
        self.h = h
        v = np.empty_like(y)
        v[0], v[-1] = y[1]-y[0], y[-1]-y[-2]
        v[1], v[-2] = (y[2]-y[0])/2, (y[-1]-y[-3])/2
        v[2:-2] = ((y[:-4]-y[4:])+8*(y[3:-1]-y[1:-3]))/12
        self.a = y[:-1]
        self.b = v[:-1]
        self.c = 3*np.diff(y)-2*v[:-1]-v[1:]
        self.d = v[:-1]+v[1:]-2*np.diff(y)

    def evaluate(self, x):
        u = x/self.h
        i = int(u)
        assert 0 <= u < len(self.a)
        f = u-i
        return ((self.d[i]*f+self.c[i])*f+self.b[i])*f+self.a[i]

    def curvature(self, x, y):
        """Supremum of |F''| on the cells from x to y, including knot limits."""
        m, n = x/self.h, y/self.h
        assert 0 <= m <= n < len(self.a)
        top = 0.
        for i in range(int(m), int(n)+1):
            for t in [max(0., m-i), min(1., n-i)]:
                top = max(top, abs(2*self.c[i]+6*self.d[i]*t))
        return top/self.h**2


def read_alcu(path):
    rows = path.read_text(encoding="ascii").splitlines()
    assert rows[3].split() == ["2", "Al", "Cu"]
    n, h, m, g, rc = rows[4].split()
    data = iter(" ".join(rows[5:]).split())
    F, R = {}, {}
    for i in (1, 2):
        for _ in range(4):
            next(data)
        F[i] = Table(np.array([float(next(data)) for _ in range(int(n))]), float(h))
        R[i] = Table(np.array([float(next(data)) for _ in range(int(m))]), float(g))
    return F, R, float(rc)


def defect(points, types, swaps, tables):
    F, R, rc = tables
    (u, v), (a, b) = swaps
    assert len(set([u, v, a, b])) == 4
    assert types[u] != types[v] and types[a] != types[b]
    assert min(np.linalg.norm(points[i]-points[j]) for i in (u, v) for j in (a, b)) > rc
    def near(i):
        return set(np.where(np.linalg.norm(points-points[i], axis=1) < rc)[0])
    common = sorted((near(u) | near(v)) & (near(a) | near(b)))
    assert not set(common).intersection((u, v, a, b))
    result, bound, knots = [], [], 0
    for i in common:
        dist = np.linalg.norm(points-points[i], axis=1)
        def rho(j, k):
            return R[types[k]].evaluate(dist[j]) if dist[j] < rc else 0.
        def incr(j, k):
            return (rho(j, k)-rho(j, j))+(rho(k, j)-rho(k, k))
        x = math.fsum(rho(j, j) for j in sorted(near(i)-{i}))
        s, t = incr(u, v), incr(a, b)
        f = F[types[i]]
        nodes = [x, x+s, x+t, x+s+t]
        lo, hi = min(nodes), max(nodes)
        knots += int(hi/f.h)-int(lo/f.h)
        L = f.curvature(lo, hi)
        w, y, z, h = map(f.evaluate, nodes)
        result.append(math.fsum((w, -y, -z, h)))
        bound.append(L*abs(s*t))
    return len(common), math.fsum(result), math.fsum(bound), knots


def joint_screen(E, bound, beta=20., p=.45, q=.45):
    """Average and worst row cost and a stale energy increment, at beta in 1/eV."""
    w = np.exp(-beta*(E-E.min()))
    r = math.exp(-beta*bound)
    a, b, c, d = w
    s = np.array([b, a, d, c])
    t = np.array([c, d, a, b])
    A, B = s/w, t/w
    u, v = p*np.minimum(A, 1), q*np.minimum(B, 1)
    stale = w*u*v
    R = math.fsum([stale[0], -stale[1], -stale[2], stale[3]])
    delta = math.fsum([E[0], -E[1], -E[2], E[3]])
    top = np.minimum(1., np.minimum(A, B))
    width = np.minimum(top, A*B/r)-np.minimum(top, A*B*r)
    call = 2*p*q*width
    assert np.min(call) >= -1.e-15 and np.max(call) < 1
    return (float(w@call/w.sum()), float(max(call)), float(R*delta/w.sum()),
            float(2*abs(R)/w.sum()))


def report(lmp, tables, points, types, swaps):
    E = energies(lmp, types, swaps)
    touched, pred, bound, knots = defect(points, types, swaps, tables)
    delta = math.fsum((E[0], -E[1], -E[2], E[3]))
    avg, worst, drift, tv = joint_screen(E, bound)
    err = abs(delta-pred)
    assert err < 5.e-10 and abs(pred) <= bound+2.e-12, (pred, bound, delta)
    assert drift > -1.e-15
    return [touched, pred, bound, err, knots, avg, worst, drift, tv, *E]


def summary(rows):
    ar = np.array(rows)
    ix = np.argmax(abs(ar[:, 1]))
    return {
        "squares": len(rows),
        "max_shared": int(max(ar[:, 0])),
        "largest_abs_delta_eV": float(abs(ar[ix, 1])),
        "largest_abs_delta_index": int(ix),
        "worst_error_eV": float(max(ar[:, 3])),
        "crossed_knot_counts": int(sum(ar[:, 4])),
        "max_endpoint_row_query": float(max(ar[:, 6])),
        "mean_equilibrium_query": float(np.mean(ar[:, 5])),
        "max_heating_eV": float(max(ar[:, 7])),
        "max_stale_tv": float(max(ar[:, 8])),
        "positive": int(sum(ar[:, 1] > 1e-12)),
        "negative": int(sum(ar[:, 1] < -1e-12)),
    }


def alcu_suite(lmp, path, tables):
    small, bulk, separate = [], [], []
    elements = ["Al", "Cu"]
    for center in [1, 2]:
        for orientation in [(1, 2), (2, 1)]:
            types = [center, 1, 2, *orientation]
            for x in [3.4, 3.7, 4., 4.5, 5.0, 5.7, 6.2]:
                for y in [3.4, 4.0, 4.7, 5.5, 6.1]:
                    xyz = five(x, y)
                    cell(lmp, path, elements, xyz, types)
                    small.append(report(lmp, tables, xyz, types, [(1, 2), (3, 4)]))
    ix = np.array([(i, j, k) for i in range(-7, 8)
                   for j in range(-7, 8) for k in range(-7, 8) if (i+j+k) % 2 == 0])
    xyz = 2.025*ix
    rng = np.random.default_rng(951337)
    types = rng.choice([1, 2], len(xyz), p=[.72, .28])
    inside = np.where(abs(ix).max(axis=1) <= 3)[0]
    left = inside[types[inside] == 1]
    right = inside[types[inside] == 2]
    rc = tables[2]
    cell(lmp, path, elements, xyz, types)
    samples = set()
    for _ in range(100000):
        u, a = rng.choice(left, size=2, replace=False)
        v, b = rng.choice(right, size=2, replace=False)
        pairs = tuple(sorted([(u, v), (a, b)]))
        if pairs in samples:
            continue
        sep = min(np.linalg.norm(xyz[i]-xyz[j]) for i in (u, v) for j in (a, b))
        if sep <= rc:
            continue
        if sep > 2*rc:
            if len(separate) >= 16:
                continue
            dst = separate
        else:
            if len(bulk) >= 128:
                continue
            dst = bulk
        samples.add(pairs)
        row = report(lmp, tables, xyz, types, pairs)
        if (dst is bulk and row[0]) or dst is separate:
            dst.append(row)
        for atom in (u, v, a, b):
            lmp.command(f"set atom {atom+1} type {types[atom]}")
        if len(bulk) == 128 and len(separate) == 16:
            break
    assert len(bulk) == 128 and len(separate) == 16, (len(bulk), len(separate))
    assert all(row[0] == 0 and row[1] == 0. for row in separate)
    return {"isolated": small, "fcc": bulk, "disjoint": separate}, len(xyz)


def run():
    default = Path(lammps.__file__).parent/"share"/"lammps"/"potentials"/"AlCu.eam.alloy"
    parser = argparse.ArgumentParser()
    parser.add_argument("--table", type=Path, default=default)
    parser.add_argument("--save", type=Path, help="Optional location for the JSON and CSV files")
    args = parser.parse_args()
    print_table = hashlib.sha256(args.table.read_bytes()).hexdigest()
    assert print_table == "02ac4b7c6189b1ab94d5d542dadb1e6217e92fa26533af40b84f07dde5c421a1"
    tables = read_alcu(args.table)
    lmp = lammps.lammps(cmdargs=["-screen", "none", "-log", "none"])
    try:
        out = {"LAMMPS": lmp.version(), "numpy": np.__version__, "sha256": print_table}
        with tempfile.TemporaryDirectory(dir=Path.cwd(), prefix="setfl-") as folder:
            out["synthetic"] = synthetic_suite(lmp, Path(folder)/"ideal.eam.alloy")
        rows, size = alcu_suite(lmp, args.table, tables)
    finally:
        lmp.close()
    out.update({k: summary(v) for k, v in rows.items()})
    out["fcc_atoms"] = size
    data = json.dumps(out, indent=2, sort_keys=True)+"\n"
    print(data, end="")
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)
        (args.save/"energy.json").write_bytes(data.encode())
        header = ("shared,delta_eV,bound_eV,abs_err_eV,crossed_knots,"
                  "weighted_query,max_query,heat_eV,tv,E00_eV,E10_eV,E01_eV,E11_eV")
        for key in rows:
            with (args.save/(key+".csv")).open("w", encoding="ascii", newline="\n") as f:
                np.savetxt(f, rows[key], fmt="%.16g", delimiter=",", header=header, comments="")


if __name__ == "__main__":
    run()
