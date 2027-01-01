"""LP checks of the minimax formula and a sharp taper test."""
from pathlib import Path
from itertools import product
import csv
import numpy as np
from scipy.optimize import linprog

OUT=Path(__file__).resolve().parents[1]/"results"


def repair(d,b,p,q,noise):
    S=np.clip(p+q,-d-noise-b,d+noise+b)
    T=np.clip(p-q,-d-noise+b,d+noise-b)
    x,y=(S+T)/2,(S-T)/2
    err=(max(abs(p+q)-(d+noise+b),0)+max(abs(p-q)-(d+noise-b),0))/2
    N=np.array([[d,b,x,y],[b,d,y,x],[x,y,d,b],[y,x,b,d]])+noise*np.eye(4)
    assert abs(max(abs(p-x),abs(q-y))-err)<1.e-11
    assert np.linalg.eigvalsh(N)[0]>-1.e-10
    # A relaxation over all four cross entries. All 16 sign tests are necessary.
    A=[]
    B=[]
    for i,j,u,v in product((-1,1),repeat=4):
        A.append([-2*i*u,-2*i*v,-2*j*u,-2*j*v,0])
        B.append(4*(d+noise)+2*b*(i*j+u*v))
    for i,k in enumerate((p,q,q,p)):
        for l in (-1,1):
            row=np.zeros(5)
            row[i]=l
            row[4]=-1
            A.append(row)
            B.append(l*k)
    lp=linprog([0,0,0,0,1],A_ub=A,b_ub=B,bounds=[(None,None)]*4+[(0,None)],method="highs")
    assert lp.success and abs(lp.fun-err)<1.e-9
    return x,y,err,lp.fun


def run():
    with (OUT/"line.csv").open() as f:
        r=next(csv.DictReader(f))
    line=[float(r[k]) for k in ("d","b","p","q")]
    with (OUT/"repairs.csv").open("w",newline="") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow(["noise_var","p_new","q_new","max_edit","sign_LP"])
        for noise in (0,.0025,.005,.01,.015,.02,.021,.022,.025):
            out.writerow([f"{v:.12g}" for v in (noise,*repair(*line,noise))])
    rng=np.random.default_rng(429)
    for i in range(2048):
        d=rng.uniform(0.,3.)
        b=rng.uniform(-d,d) if i%4 else d*(-1)**(i//4)
        p,q=rng.normal(size=2)*2
        noise=0 if i%3==0 else rng.random()
        repair(d,b,p,q,noise)
    # Global Gram taper from two partition masks on this quartet.
    U=np.eye(2)[[0,0,1,1]]
    V=np.eye(2)[[0,1,0,1]]
    T=(U@U.T+V@V.T)*.5
    assert np.linalg.eigvalsh(T)[0]>=-1.e-12
    w=np.array([1,-1,-1,1])
    assert w@T@w==0 and w@(2*T-np.eye(4))@w==-4
    print("2048 synthetic blocks, 9 line repairs and the two-partition taper passed")


if __name__=="__main__":
    run()
