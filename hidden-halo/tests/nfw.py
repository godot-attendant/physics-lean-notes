"""NFW exterior with fixed enclosed mass and two bounded, continuous continuations."""
from pathlib import Path
import sys, math, csv
import astropy.units as u
from gammapy.astro.darkmatter import NFWProfile
from gammapy.maps import WcsGeom
import numpy as np
from scipy.integrate import quad
import mpmath as mp
from versions import exact_classes
from reference import sky_weight_moment, rays

DIST,RS,OUT,H = 76., .18, 1., .05
KPC = u.kpc.to(u.cm)

def full_square(n):
    """Use B = B_max(phi)*v^3, s = B*sinh(t) in 8 congruent TAN sectors."""
    nodes,w = np.polynomial.legendre.leggauss(n)
    x = (nodes+1)*.5
    w = w*.5
    az = x[:,None]*(math.pi/4)
    h = math.radians(H)/np.cos(az)
    outer = DIST*h/np.sqrt(1+h*h)
    b = outer*x[None,:]**3
    tmax = np.arccosh(OUT/b)
    sech = 1/np.cosh(tmax[...,None]*x)
    line = 2*RS**2*tmax*np.sum(w*sech/(1+b[...,None]/(sech*RS))**4,axis=-1)
    area = 3*outer*x[None,:]**2/(DIST**2*np.sqrt(1-(b/DIST)**2))
    return float(2*math.pi*np.sum(w[:,None]*w[None,:]*area*line))

def sphere(R):
    c = R/RS
    with mp.workdps(60):
        z = mp.mpf(R)/RS
        M = float(3*(1+z)**2*(mp.log1p(z)-z/(1+z))/z**2)
    def integrand(x):
        y = x*R/DIST
        w = math.atanh(y)/y if y else 1.
        return 3*w*((1+c)/(1+c*x))**4
    q = quad(integrand,0,1,epsabs=1.e-13,epsrel=1.e-13)[0]
    rho = 1/(c*(1+c)**2)
    v = 4*math.pi*R**3*rho**2/(3*DIST**2)
    return M, q, v

class Probe:
    def __init__(self, obj, R=0., b=1., a=1.):
        self.obj,self.R,self.b,self.a = obj,R,b,a
        self.closest,self.rays,self.density = math.inf,0,0
    def __call__(self, r):
        v = r.to_value(u.kpc)
        self.closest = min(self.closest,v.min().item())
        self.rays += 1
        self.density += v.size
        values = self.obj(r)
        inside = v < self.R
        if np.any(inside):
            values[inside] = self.obj(self.R*u.kpc)*np.maximum(
                1.,(self.b/np.maximum(v[inside]/self.R,self.a))**2)
        return values

def main(cache=None):
    classes = exact_classes(cache)
    ref = full_square(112)
    assert abs(full_square(72)/ref-1) < 1.e-11
    print("reference square",ref)
    geom = WcsGeom.create(npix=(4,4),binsz=H,proj="TAN",skydir=(0,0),frame="galactic")
    obj = NFWProfile(r_s=RS*u.kpc)
    def evaluate(cls,pr):
        factory = cls(geom,pr,DIST*u.kpc,rmax=OUT*u.kpc,annihilation=True)
        data = factory.compute_jfactor().to_value("GeV2 cm-5")/KPC
        return data, float(np.sum(data[1:3,1:3]))
    probes = {key: Probe(obj) for key in classes}
    actual = {k:evaluate(cls,probes[k]) for k,cls in classes.items()}
    for k,pr in probes.items():
        print(k,"rays",pr.rays,"density",pr.density,"min",pr.closest,
              "base error",actual[k][1]/ref-1,flush=True)
    R = .9*min(pr.closest for pr in probes.values())
    assert R < DIST*math.sin(math.atan(math.radians(H)))
    M,Q0,V = sphere(R)
    unit = quad(
        lambda x: 3*x*x*math.atanh(x*R/DIST)/(x*R/DIST),0.,1.)[0]
    results=[]
    for L in [10.,100.,1000.]:
        b = ((M-1)/(2*(1-1/L)))**(1/3)
        profiles = {"low":(1.,(3-M)/2),"high":(b,b/L)}
        J={}
        for name,(b,a) in profiles.items():
            assert 0<a<=b<=1 and b/a <= L*(1+1e-12)
            assert abs((1+2*b*b*(b-a))-M)<1.e-13
            q = sky_weight_moment(R,DIST,b,a,2)
            assert abs(q-rays(R,DIST,b,a,2))<2e-12*max(1.,q)
            truth = ref + V*((unit+q)-Q0)
            J[name] = truth
            for k,cls in classes.items():
                pr = Probe(obj,R,b,a)
                arr, est = evaluate(cls,pr)
                assert pr.closest>R and np.array_equal(arr,actual[k][0])
                results.append((k,name,L,pr.rays,pr.density,pr.closest,R,M,b,a,
                                est,ref,est/ref-1,truth,est/truth-1,unit+q,Q0,V))
        print("R",R,"M",M,"L",L,"J",J,"best worst error",
              (J['high']-J['low'])/(J['high']+J['low']),flush=True)
    out = Path(__file__).resolve().parents[1]/"results"
    out.mkdir(exist_ok=True)
    with (out/"nfw.csv").open("w",newline="") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(("code case L rays density_values closest R mass b a computed ref_nfw "
                    "nfw_error truth signed_relative new_core nfw_core V").split())
        w.writerows(results)
    print("map runs",len(results)+len(classes),"all checks passed")

if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else None)
