"""Controlled, fixed-time radial-velocity benchmark vs redshift."""
from pathlib import Path
import sys
import csv
import numpy as np
from scipy.integrate import quad
from scipy.special import spherical_jn, eval_legendre
from upstream import spectrum, routines, weights, flip_matrix

OUT=Path(__file__).resolve().parents[1]/"results"


def distance(z):
    return 2997.92458*quad(lambda x: 1/np.sqrt(.3*(1+x)**3+.7),0,z,epsabs=1.e-14)[0]


def run(cache):
    OUT.mkdir(exist_ok=True)
    ref=routines(cache)
    redshifts=(.005,.01,.015,.02,.025,.03,.035,.04,.05,.06)
    mu=np.array([-.95,-.5,0.,.45,.8,.93,.949999,.95,.950001,.97,.99,.999,.9999,1.])
    ell=np.arange(201)
    angular=(2*ell[:,None]+1)*eval_legendre(ell[:,None],mu)
    data=[]
    for kind in ("tt","mm"):
        k,p,f=spectrum(kind,cache)
        w=weights(k,p,f)
        d={z:spherical_jn(ell[:,None],k*distance(z),derivative=True) for z in redshifts}
        for z0,z in [(z,z) for z in redshifts]+[(.02,z) for z in redshifts if z!=.02]:
            g=(d[z0]*d[z])@w
            low=g[1:21]@angular[1:21]
            high=g[1:]@angular[1:]
            switch=np.where(mu>=.95,high,low)
            for i,t in enumerate(mu):
                if z0==z and t==1:
                    full=w.sum()/3
                else:
                    coords=(np.array([0.,np.arccos(t)]),np.zeros(2),
                            np.array([distance(z0),distance(z)]))
                    full=flip_matrix(ref,coords,k,p,f)[0,1]
                zero=full-g[0]
                rows=[z0,z,t,distance(z0),distance(z),full,g[0],zero,low[i],high[i],
                      switch[i],switch[i]-zero]
                data.append([kind,*rows])
    err=[abs(row[10]-row[8]) for row in data]
    print("pairs",len(err),"max L200 vs full-minus-monopole",max(err))
    assert max(err)<1.e-5
    print("max switch",max(abs(row[-1]) for row in data))
    with (OUT/"benchmark.csv").open("w",newline="") as file:
        wr=csv.writer(file,lineterminator="\n")
        wr.writerow(["input","z1","z2","cos_angle","r1","r2","reference_inclusive",
                     "removed_monopole","reference","L20","L200","switch","switch_minus_reference"])
        for kind,*row in data:
            wr.writerow([kind,*[f"{v:.12g}" for v in row]])


if __name__=="__main__":
    run(sys.argv[1] if len(sys.argv)>1 else None)
