"""Independent exact arithmetic, spectral-radius, and peak-control checks."""
from fractions import Fraction as F
from pathlib import Path
from math import sqrt
import json
import sys
import numpy as np
from scipy.optimize import linprog
import scipy
from law import margin, rotating, schedule, unprimed_limit

here = Path(__file__).resolve().parent

def profiles():
    err = 0.
    tied = []
    for n in range(3, 259):
        j, peak, e = schedule(n)
        assert len(e) == n and e[-1] == 0 and max(map(abs,e)) == peak
        assert sum(e) == -F(1,2) and sum(i*f for i,f in enumerate(e,1)) == 0
        if j*(j+1) == n*(n-1)//2:
            tied.append(n)
        # Simulate the difference equation in the original half-kick variables.
        x, v, old = F(0), F(0), F(1)
        for f in e:
            v += old/2
            x += v
            v += f/2
            old = f
        assert x == v == old == 0
        # LP variables include the full correction sequence and one cap.
        # Build the constraints from the two endpoint errors and constrain the
        # last coefficient to zero. The pivot and the dual formula are unused.
        i = np.arange(1,n+1)
        mat = np.c_[np.vstack([np.identity(n), -np.identity(n)]), -np.ones(2*n)]
        eq = np.zeros((2,n+1))
        eq[0, :n], eq[1, :n] = 1., n-i
        eq[0,n-1] = .5
        lp = linprog(np.r_[np.zeros(n),1.], A_ub=mat, b_ub=np.zeros(2*n),
                     A_eq=eq, b_eq=[-.5,-n/2], method="highs",
                     bounds=[(None,None)]*(n-1)+[(0.,0.),(0.,None)])
        assert lp.success
        err = max(err,abs(lp.fun-float(peak)))
    assert err < 1.e-10
    return dict(profiles=256, lp_error=err, ties=tied)

def rational_orbit():
    r = F(5,11)
    rows = {}
    for label, y in (("cold",[F(0),F(0)]), ("warm",[F(1,2),F(-1)])):
        x = [F(1,2), F(1)]
        values = {}
        for k in range(81):
            qx, qy = sum(a*a for a in x), sum(a*a for a in y)
            if k % 8 == 0:
                values[str(k)] = float(qx)
            if label == "warm":
                assert qx == F(5,4)**(k+1) == qy
            else:
                assert qx+qy >= F(3,4)*F(5,4)**k
            G = rotating(k)
            assert G[1][0] == G[0][1]
            tr, det = G[0][0] + G[1][1], G[0][0]*G[1][1] - G[0][1]**2
            for g in (F(5,16), F(55,28)):
                assert g*g-tr*g+det == 0
            s = [a+r*b for a,b in zip(x,y)]
            y = [sum(a*b for a,b in zip(row,s)) for row in G]
            x = [a-b for a,b in zip(x,y)]
        rows[label] = values
    return rows

def spectral():
    # For a fixed rotation increment, diagonalize the gain in the moving frame
    # and diagonalize the full 4 by 4 transition numerically.
    rng = np.random.default_rng(491601)
    eye = np.eye(2)
    worst = 0.
    least = float("inf")
    counts = {"flip":0,"interior":0,"below":0,"critical":0,"above":0}
    for _ in range(2000):
        n = int(rng.integers(1,13))
        r = rng.uniform(.025,.49)
        a = max(r,n/2-r)+rng.uniform(.06,3.1)*n
        g, c = margin(n,r,a,0)
        critical = sqrt(g)
        s = sqrt(max(0.,1-c*c))
        counts["interior" if c > -1+1e-9 else "flip"] += 1
        turn = np.kron(eye,np.array([[c,s],[-s,c]]))
        for name, b in (("below", .90*critical), ("critical", critical),
                        ("above", (critical+a)/2)):
            counts[name] += 1
            K = np.diag([1/(a-b),1/(a+b)])
            L = turn @ np.block([[eye-n*K,-n*r*K],[K,r*K]])
            rho = np.max(np.abs(np.linalg.eigvals(L)))
            if name == "below":
                assert rho < 1.
            elif name == "above":
                assert rho > 1.
            else:
                worst = max(worst,abs(1-rho))
                continue
            least = min(least, abs(rho-1))
    assert worst < 2e-10
    return {**counts,"edge_error":float(worst),"smallest_gap_off_edge":float(least)}

def switching():
    rng = np.random.default_rng(69851)
    worst = -1e20
    worst_defect = 0.
    for _ in range(12000):
        m = int(rng.integers(2,8))
        B = int(rng.integers(1,24))
        n = int(rng.integers(1,B+1))
        M, Fm, h = rng.uniform(.02,4,3)
        r = Fm/(2*(M+Fm))
        P = unprimed_limit(M,Fm,h,B)
        eig = rng.uniform(0,P,m)
        eig[0] = P
        basis, _ = np.linalg.qr(rng.normal(size=(m,m)))
        A = (basis * eig) @ basis.T
        v,u,y = rng.normal(size=(3,m))
        d = h*(1/M+1/Fm)*A@(v-u)
        w = v-r*y
        x = w-u
        # Direct accumulation in the physical variables, independent of orbit formulas.
        v1 = v-r*y - 2*r*(n-.5)*d
        u1 = u+n*(1-2*r)*d
        xp = v1-r*d-u1
        E = x@x+B*r*(y@y)
        Ep = xp@xp+B*r*(d@d)
        loss = n*r*((d-y)@(d-y))+(B-n)*((n-r)*(d@d)+r*(y@y))
        slack = 2*n*((v-u)@d-(B/2+r)*(d@d))
        worst = max(worst, Ep-E)
        assert slack > -1.e-10
        worst_defect = max(worst_defect,abs(Ep+loss+slack-E),
                           np.max(np.abs(M*(v1-v)+Fm*(u1-u)-M*r*(d-y))))
    assert worst < 1.e-10 and worst_defect < 1.e-10
    return dict(exchanges=12000,largest_increment=float(worst),max_error=float(worst_defect))

def main():
    data = {"numpy":np.__version__,"scipy":scipy.__version__,"rational":rational_orbit(),
            "switching":switching(), "spectral":spectral(), "repair":profiles()}
    print(json.dumps(data,indent=2))
    ref = here/"reference.json"
    if "--record" in sys.argv:
        ref.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8",newline="\n")
    else:
        old = json.loads(ref.read_text(encoding="utf8"))
        assert old["rational"] == data["rational"]
        for key, ids in (("repair",("profiles","ties")),("switching",("exchanges",)),
                         ("spectral",("flip","interior","below","critical","above"))):
            assert all(old[key][k] == data[key][k] for k in ids)

if __name__ == "__main__":
    main()
