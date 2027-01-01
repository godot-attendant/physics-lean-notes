from pathlib import Path
import sys, csv, warnings, math
import numpy as np
import astropy.units as u
from gammapy.maps import WcsGeom
from versions import exact_classes

KPC = u.kpc.to(u.cm)
DISTANCE = 10.
H = .05
PITCH = DISTANCE*math.radians(H)
RMAX = 5*PITCH

class Monitor:
    def __init__(self, R, b, a):
        self.R, self.b, self.a = R, b, a
        self.minima = []
        self.evaluations = 0

    def __call__(self, r):
        x = r.to_value("kpc")/self.R
        self.minima.append(x.min().item())
        self.evaluations += x.size
        return np.maximum(1., (self.b/np.maximum(x, self.a))**2)*(u.GeV/u.cm**3)

def run(cls, n, power, R, b, a, opts):
    geom = WcsGeom.create(npix=(n,n), binsz=H, proj="TAN",
                          skydir=(0,0), frame="galactic")
    monitor = Monitor(R, b, a)
    factory = cls(geom,monitor,DISTANCE*u.kpc,rmax=RMAX*u.kpc,annihilation=power==2)
    with warnings.catch_warnings(record=True) as msgs:
        warnings.simplefilter("always")
        values = factory.compute_jfactor(**opts)
    unexpected = [w for w in msgs if not str(w.message).startswith("A pixel center coincides")]
    if unexpected:
        raise RuntimeError([str(w.message) for w in unexpected])
    m = n//2
    arr = values.to_value("GeV2 cm-5" if power==2 else "GeV cm-2")/KPC
    central = arr[(n-1)//2:m+1,(n-1)//2:m+1]
    return arr, (central.sum().item(), min(monitor.minima), len(monitor.minima),
                 monitor.evaluations,len(msgs))

def main(cache=None):
    from reference import profiles, square, sky_weight_moment, rays
    rows = []
    classes = exact_classes(cache)
    for label,n,scale in [("even",4,.48),("odd",5,1/6),
                          ("visible_even",4,.85),("visible_odd",5,.44)]:
        R = scale*PITCH
        half = math.radians(H)*(1 if n%2==0 else .5)
        assert R < DISTANCE*math.sin(math.atan(half))
        const = square(DISTANCE,RMAX,half)
        assert abs(const-square(DISTANCE,RMAX,half,24)) < 1e-13*const
        volume = 4*math.pi*R**3/(3*DISTANCE**2)
        visible = label.startswith("visible")
        cases = profiles(R,DISTANCE,3 if visible else 1000)
        if visible:
            cases = {k:v for k,v in cases.items() if k in ("flat","low")}
        for key,cls in classes.items():
            for power in (1,2):
                truths = {}
                for name,(b,a) in cases.items():
                    arr, (estimate,mind,calls,count,warnings) = run(cls,n,power,R,b,a,{})
                    if name=="flat":
                        baseline = arr.copy()
                    same = np.array_equal(arr,baseline)
                    assert same == (not visible or name=="flat")
                    assert (mind > 1) == (not visible)
                    mm = 1+2*b*b*(b-a)
                    qq = 1+4*b**3*(b/a-1)
                    moment = sky_weight_moment(R,DISTANCE,b,a,power)
                    los = rays(R,DISTANCE,b,a,power)
                    delta = abs(los-moment)/max(1,moment)
                    assert delta < 1.e-12
                    truth = const + volume*moment
                    truths[name]=truth
                    err = estimate/truth - 1
                    if name=="flat":
                        assert abs(err)<.004
                    if not visible and name in ("high","Dmatched") and power==2:
                        assert err<-.79
                    rows.append((key,label,power,name,scale,b,a,mm,qq,mind,calls,
                                 count,warnings,int(same),const,volume,moment,delta,
                                 estimate,truth,err))
                if not visible:
                    if power==1:
                        assert abs(truths["low"]/truths["Dmatched"]-1) < 2e-14
                    else:
                        lo,hi = truths["low"],truths["high"]
                        print(key,label,"J low/high",lo,hi,"ratio",hi/lo,
                              "best worst relative error",(hi-lo)/(hi+lo),flush=True)
    out = Path(__file__).resolve().parents[1]/"results"
    out.mkdir(exist_ok=True)
    with (out/"maps.csv").open("w",newline="") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(("code geometry exponent case R_pitch b a M Q closest_over_R rays "
                    "density_values centers_warned identical_to_flat base volume "
                    "weighted_excess ref_disagreement computed truth signed_relative").split())
        w.writerows(rows)
    print("map runs",len(rows),"density samples",sum(r[11] for r in rows))
    print("independent reference discrepancy",max(r[17] for r in rows))
    print("all checks passed")

if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else None)
