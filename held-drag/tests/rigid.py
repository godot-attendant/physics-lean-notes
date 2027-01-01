"""Serial force-stage experiments using the public LAMMPS Python interface.

Run on one rank only. No LB solver or custom rigid-body changes are required.
Both public forces are applied in reduced units. Each of the four equal point
masses gets a quarter of the requested net force. Total body mass is one.
"""
import csv
import importlib.metadata
import json
import math
from pathlib import Path
import sys
from law import rotating, schedule

from lammps import lammps, LMP_STYLE_LOCAL, LMP_TYPE_ARRAY
import numpy as np

here = Path(__file__).resolve().parent
h = 0.005
r = 5/11
Mfluid = 10.

def body(v, mode):
    lmp=lammps(cmdargs=["-log","none","-screen","none"])
    lmp.commands_string(f"""
units lj
atom_style molecular
atom_modify map array sort 0 0.0
boundary f f f
region cell block -4000 4000 -4000 4000 -4000 4000
create_box 1 cell
create_atoms 1 single 1 0 1 units box
create_atoms 1 single -1 0 1 units box
create_atoms 1 single 0 1 -1 units box
create_atoms 1 single 0 -1 -1 units box
set group all mol 1
mass 1 0.25
velocity all set {v[0]} {v[1]} 0 units box
pair_style zero 5.0
pair_coeff * *
neighbor 1.0 nsq
timestep {h}
fix load all external {mode}
fix body all rigid/small molecule
compute stats all rigid/local body x y vx vy vz omegax omegay omegaz
thermo 100000
""")
    return lmp

def read(lmp):
    return lmp.numpy.extract_compute("stats",LMP_STYLE_LOCAL,LMP_TYPE_ARRAY)[0].copy()

def gain(k):
    return np.array(rotating(k),dtype=float)

def write_array(lmp, increment):
    """Argument equals h times body acceleration."""
    f = lmp.numpy.fix_external_get_force("load")
    assert f.shape == (4,3), f.shape
    f[:,:] = [*(increment/(4*h)),0.]

def setup(v, increment):
    lmp = body(v,"pf/array 1")
    write_array(lmp,increment)
    lmp.command("run 0")
    return lmp

def run(lmp,n,f):
    write_array(lmp,f)
    lmp.command(f"run {n} pre no post no")
    return read(lmp)

def err(a,b):
    return float(np.max(np.abs(np.asarray(a)-np.asarray(b))))

def step_gain(k, frozen=False):
    # Independent construction by returning to the lab frame.
    ang = math.atan2(2,1)*(0 if frozen else k)
    c,s = math.cos(ang),math.sin(ang)
    R = np.array([[c,-s],[s,c]])
    return R @ (np.array([[43.,-6.],[-6.,8.]])*(5/112)) @ R.T

def rows_array(mode, steps):
    warm = mode=="warm"
    frozen = mode=="fixed"
    corrected = mode=="reconstruct"
    x = np.array([.5,1.])
    y = np.array([.5,-1.]) if warm else np.zeros(2)
    v = x+r*y
    u = np.zeros(2)
    lmp = setup(v,-2*r*y)
    old = y.copy()
    labels = []
    pos = np.zeros(2)
    for k in range(steps+1):
        data = read(lmp)
        v = data[2:4]
        xx = v-u-r*old
        pc = v+Mfluid*u-r*old
        q = float(xx@xx)
        discrepancies = [err(xx,x),err(pc,[.5,1.]),err(data[:2],pos),err(data[4:],0.)]
        if warm:
            discrepancies.append(abs(q - (5/4)**(k+1))/max(q,1))
        if mode=="cold":
            assert q+old@old >= .75*(5/4)**k-1.e-10
        labels.append([mode,1,k,*xx,q,*pc,max(discrepancies)])
        if k==steps:
            break
        g = gain(k if not frozen else 0)
        d = g@(xx if corrected else v-u)
        pos += h*(v-r*old)
        run(lmp,1,-2*r*d)
        u += (1-2*r)*d
        old = d
        y = step_gain(k,frozen)@(x if corrected else x+r*y)
        x = x-y
    lmp.close()
    return labels

def rows_callback(n,steps):
    lmp = body([.5,1.],f"pf/callback {n} 1")
    events = []
    exceptions = []
    u = np.zeros(2)
    x = np.array([.5,1.])
    # Exclude setup. The first n force stages carry zero force. The k=0
    # state is the incoming half-step at step n, before the fresh force.
    def callback(caller,t,nlocal,tags,pos,forces):
        nonlocal x,u
        try:
            assert nlocal==4
            forces[:,:] = 0.
            if t==0:
                return
            k = t//n - 1
            assert t%n==0 and k==len(events)
            data = read(lmp)
            w = data[2:4].copy()
            vdir = lmp.numpy.extract_atom("v")[:4].mean(axis=0)
            xx, pc = w-u, w+Mfluid*u
            q = float(xx@xx)
            discrepancies = [err(w,vdir[:2]),err(data[4:],0.),err(pc,[.5,1.]),err(xx,x)]
            assert q <= (27/28)**(2*k)*1.25 + 1.e-10
            events.append(["callback",n,k,*xx,q,*pc,max(discrepancies)])
            if k!=steps:
                d = gain(k)@xx/n
                forces[:,:] = [*(-2*r*d/(4*h)),0.]
                u += (1-2*r)*n*d
                x = x-step_gain(k)@x
        except Exception as e:
            exceptions.append((t,repr(e)))
            forces[:,:] = 0.
    lmp.set_fix_external_callback("load",callback)
    lmp.command(f"run {(steps+1)*n}")
    lmp.close()
    assert not exceptions, exceptions[:2]
    assert len(events)==steps+1
    return events

def block_checks():
    rng = np.random.default_rng(4892)
    v = np.array([.2,-.08])
    old = np.array([.3,.12])
    lmp = setup(v,old)
    pos = np.zeros(2)
    worst = {"position":0.,"velocity":0.,"off_axis":0.,"carry":0.}
    blocks = []
    # A compensation block is followed by a probe using a new force.
    # Any wrong outgoing cache changes the probe displacement and impulse.
    for rep in range(3):
        for n in rng.permutation(np.arange(1,65)):
            target = rng.uniform(-.02,.02,size=2)
            mid = v+.5*old
            v += .5*old + (n-.5)*target
            pos += n*h*(mid+.5*(n-1)*target)
            data = run(lmp,int(n),target)
            old = target
            worst["position"] = max(worst["position"],err(data[:2],pos))
            worst["velocity"] = max(worst["velocity"],err(data[2:4],v))
            worst["off_axis"] = max(worst["off_axis"],err(data[4:],0.))
            if n < 3:
                continue
            target = rng.uniform(-.02,.02,size=2)
            j,peak,e = schedule(int(n))
            v += n*target
            pos += n*h*(v-.5*n*target)
            for value in e:
                data = run(lmp,1,target+float(value)*(old-target))
            old = target
            blocks.append([rep,int(n),j,float(peak),err(data[:2],pos),err(data[2:4],v)])
            # A zero probe advances using the final stored half kick.
            v += .5*old
            pos += h*v
            old = np.zeros(2)
            data = run(lmp,1,old)
            worst["carry"] = max(worst["carry"],err(data[:2],pos),err(data[2:4],v))
    lmp.close()
    worst["repair_position"] = max(row[-2] for row in blocks)
    worst["repair_velocity"] = max(row[-1] for row in blocks)
    return dict(plain=192,repaired=len(blocks),probes=len(blocks),worst=worst)

def main():
    rows = []
    for mode in ("warm","cold","fixed","reconstruct"):
        rows.extend(rows_array(mode,32))
    for n in (1,2,3,5,8,16):
        rows.extend(rows_callback(n,32))
    checks = block_checks()
    checks["package"] = importlib.metadata.version("lammps")
    checks["numpy"] = np.__version__
    checks["orbit_rows"] = len(rows)
    checks["worst_orbit_error"] = max(row[-1] for row in rows)
    assert max(checks["worst"].values()) < 2.e-9, checks
    assert checks["worst_orbit_error"] < 2.e-9, checks
    print(json.dumps(checks,indent=2))
    out = here/"orbits.csv"
    record = here/"lammps.json"
    if "--record" in sys.argv:
        with out.open("w",encoding="utf8",newline="") as f:
            w = csv.writer(f,lineterminator="\n")
            w.writerow(["mode","n","k","slip_x","slip_y","squared","pstar_x","pstar_y","error"])
            w.writerows(rows)
        record.write_text(json.dumps(checks,indent=2)+"\n",encoding="utf8",newline="\n")
    else:
        old = json.loads(record.read_text(encoding="utf8"))
        assert all(old[k] == checks[k] for k in ("plain","repaired","probes","orbit_rows"))
        with out.open(encoding="utf8",newline="") as f:
            data=list(csv.reader(f))[1:]
        for row,ref in zip(rows,data,strict=True):
            assert list(map(str,row[:3]))==ref[:3]
            np.testing.assert_allclose(row[3:-1],np.array(ref[3:-1],float),rtol=1.e-10,atol=2.e-9)
    for row in rows:
        if row[2]==32:
            print(row[0],row[1],row[5])

if __name__=="__main__":
    main()
