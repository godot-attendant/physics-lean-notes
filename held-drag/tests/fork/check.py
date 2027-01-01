"""Check an externally linked serial probe against the exchange identities."""
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory
import hashlib
import json
import csv
import random
import numpy as np

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from law import rotating, schedule

DT = .005
R = 5/11
COMMIT = "1c2288a98611c8baa901134121069d723f7db886"
DIGEST = "dd4b21798c85294e7d71b2bf69ed3f22de060275"

def invoke(exe, rows, name):
    with TemporaryDirectory() as temp:
        place = Path(temp)
        # The modified parser takes one line with 32 fields including the basis.
        # Unit body mass. Diagonal inertia of four equal masses in the probe.
        state = [1,1,0,0,0,1.5,1.5,1,0,0,0,.5,1,0,0,0,0,0,0,0,
                 1,0,0,0,1,0,0,0,1,1.5,1.5,1]
        assert len(state) == 32
        (place/"state.dat").write_text("1\n"+" ".join(map(str,state))+"\n",encoding="ascii")
        (place/"blocks.dat").write_text("".join(" ".join(map(str,row))+"\n"
                                                for row in rows),encoding="ascii")
        p = subprocess.run([str(exe)], cwd=place, capture_output=True, text=True, timeout=120)
        if p.returncode!=0:
            raise RuntimeError((p.returncode,p.stdout[-1400:],p.stderr[-1100:]))
        result = np.array([[float(x) for x in line.split()[1:]] for line in p.stdout.splitlines()
                           if line.startswith("observation ")])
        assert result.shape == (len(rows)+1,9),p.stdout[-1300:]
        np.testing.assert_allclose(result[0], [0,0,0,.5,1,0,0,0,0],atol=1.e-13,rtol=0.)
        archive = here/(name+".csv")
        if "--record" in sys.argv:
            with archive.open("w",encoding="utf8",newline="") as f:
                writer=csv.writer(f,lineterminator="\n")
                writer.writerow("steps,mode,in1,in2,in3,tx,ty,tz,x,y,z,vx,vy,vz,Lx,Ly,Lz".split(","))
                writer.writerow([0]*8+list(result[0]))
                for control,obs in zip(rows,result[1:],strict=True):
                    writer.writerow([*control,*obs])
        else:
            ref=np.loadtxt(archive,delimiter=",",skiprows=1)
            np.testing.assert_allclose(np.array(rows),ref[1:,:8],rtol=1.e-14,atol=1.e-15)
            np.testing.assert_allclose(result,ref[:,8:],rtol=1.e-10,atol=2.e-9)
        return result

def histories(exe):
    rng = random.Random(104892)
    rows = []
    repairs = []
    old = np.zeros(6)
    def random_load():
        return np.array([rng.uniform(-2,2) for _ in range(6)])
    for k in range(192):
        n = rng.randint(1,19)
        old = random_load()
        rows.append([n,0,*old])
        if k%3 == 1:
            n = k//3 + 3
            target = random_load()
            j,peak,plan = schedule(n)
            start = len(rows)
            for e in plan:
                rows.append([1,0,*(target+float(e)*(old-target))])
            repairs.append((start,n,target))
            old = target
    z = invoke(exe,rows,'history')
    x, v, p = z[0,:3].copy(), z[0,3:6].copy(), z[0,6:].copy()
    old = np.zeros(6)
    worst = np.zeros(3)
    for t,row in enumerate(rows):
        n = row[0]
        d = np.array(row[2:])
        # Accumulated blocks, independent of the C++ step loop.
        x += DT*n*(v+.5*DT*old[:3]+.5*(n-1)*DT*d[:3])
        v += DT*(.5*old[:3]+(n-.5)*d[:3])
        p += DT*(.5*old[3:]+(n-.5)*d[3:])
        old = d
        worst = np.maximum(worst, np.max(abs(z[t+1]-np.r_[x,v,p]).reshape(3,3),axis=1))
    fit = 0.
    for start,n,target in repairs:
        x, v, p = z[start].reshape(3,3)
        goal = np.r_[x+DT*n*(v+.5*DT*n*target[:3]),
                     v+DT*n*target[:3],p+DT*n*target[3:]]
        fit = max(fit,float(np.max(abs(z[start+n]-goal))))
    assert max(max(worst),fit)<1.e-9, (worst,fit)
    return dict(rows=len(rows),substeps=sum(row[0] for row in rows),repairs=len(repairs),
                max_abs=dict(zip(["position","velocity","angular_momentum"],map(float,worst))),
                corrected_max_abs=fit)

def feedback(exe,mode):
    matrices = [np.array(rotating(k),float) for k in range(32)]
    rows = [[1,mode,G[0,0],G[0,1],G[1,1],0,0,0] for G in matrices]
    label = "cold" if mode==1 else "reconstruct"
    measured = invoke(exe,rows,label)
    with (here.parent/"orbits.csv").open(encoding="utf8") as f:
        old = [row for row in csv.DictReader(f) if row["mode"]==label]
    assert len(old) == len(measured)
    u = np.zeros(2)
    y = np.zeros(2)
    worst = 0.
    for k,row in enumerate(old):
        v = measured[k,3:5]
        x = v-u-R*y
        q = float(x@x)
        ref = [float(row[f"slip_{c}"]) for c in "xy"]
        worst = max(worst,float(np.max(abs(x-ref))),float(np.max(abs(measured[k,5:]))))
        if k < 32:
            y = matrices[k]@(x if mode==2 else v-u)
            u += (1-2*R)*y
    assert worst < 2.e-9
    return dict(rows=len(old),last_square=q,cross_build_max_abs=worst)

def main():
    src, exe = map(lambda p:Path(p).resolve(),sys.argv[1:3])
    blob = (src/"src/RIGID/fix_rigid_small.cpp").read_bytes().replace(b"\r\n",b"\n")
    oid = hashlib.sha1(b"blob "+str(len(blob)).encode("ascii")+b"\0"+blob).hexdigest()
    assert oid==DIGEST, oid
    checks = {"revision":COMMIT,"body_blob":oid,"history":histories(exe),
              "cold":feedback(exe,1), "reconstruct":feedback(exe,2)}
    print(json.dumps(checks,indent=2))
    out = here/"reference.json"
    if "--record" in sys.argv:
        out.write_text(json.dumps(checks,indent=2)+"\n",newline="\n",encoding="utf8")
    else:
        old = json.loads(out.read_text(encoding="utf8"))
        assert all(checks["history"][key]==old["history"][key] for key in ("rows","substeps","repairs"))
        for key in ("cold","reconstruct"):
            np.testing.assert_allclose(checks[key]["last_square"],old[key]["last_square"],
                                       rtol=1.e-10,atol=2.e-9)

if __name__=="__main__":
    main()
