"""Discrete independent check by enumerating vertices of a slice, including optional pins."""
from itertools import combinations
from pathlib import Path
import csv
import numpy as np
from scipy.optimize import brentq


def slice_vertices(x, cap, w, mean, fixed, witness):
    n=len(x)
    rows=[]
    rhs=[]
    I=np.eye(n)
    rows.append(I[0])
    rhs.append(cap)
    for j in range(n-1):
        rows.extend([I[j+1]-I[j], I[j]-(x[j+1]/x[j])**2*I[j+1]])
        rhs.extend([0.,0.])
    rows.extend([-I[-1],I[-1]])
    rhs.extend([-1.,1/x[-1]**2])
    A,b=np.array(rows),np.array(rhs)
    # Independent linear constraints plus every subset of active inequalities.
    E=np.vstack([w,*[I[i] for i in fixed]])
    val=np.array([mean,*[witness[i] for i in fixed]])
    choices=np.array(list(combinations(range(len(A)),n-len(E))),dtype=int)
    systems=np.concatenate([A[choices],np.broadcast_to(E,(len(choices),*E.shape))],axis=1)
    target=np.concatenate([b[choices],np.broadcast_to(val,(len(choices),len(val)))],axis=1)
    keep=np.abs(np.linalg.det(systems))>1.e-8
    points=np.linalg.solve(systems[keep],target[keep,:,None])[...,0]
    return points[(points@A.T<=b+2.e-10).all(axis=1)]


def trial(gen,n,pins):
    x=np.sort((np.arange(n)+gen.uniform(.6,1.,size=n))/(n+.4))
    cap=gen.uniform(1.05,4.)**2
    w=gen.uniform(.3,3.,size=n)*x**2
    w/=w.sum()
    witness=[]
    f,y=1.,1.
    for z in reversed(x):
        f+=gen.uniform(.05,.95)*(min(cap,f*(y/z)**2)-f)
        y=z
        witness.append(f)
    witness=np.array(witness[::-1])
    fixed=gen.choice(n,size=pins,replace=False)
    mean=w@witness
    lo=np.ones(n)
    hi=np.minimum(cap,1/x**2)
    for i in fixed:
        factor=(x[i]/x)**2
        lo=np.maximum(lo,witness[i]*np.minimum(1.,factor))
        hi=np.minimum(hi,witness[i]*np.maximum(1.,factor))
    def fit(direction):
        def value(k):
            return np.clip(k*direction,lo,hi)
        if abs(w@lo-mean)<1.e-13:
            return lo
        if abs(w@hi-mean)<1.e-13:
            return hi
        return value(brentq(lambda k:w@value(k)-mean,0.,cap,xtol=1.e-14))
    small=fit(np.ones(n))
    large=fit(1/x**2)
    points=slice_vertices(x,cap,w,mean,fixed,witness)
    assert len(points)>0
    # For a convex quadratic the maximum is at a vertex. A nonnegative
    # directional derivative from the minimum to every vertex suffices.
    err=abs(np.max(points**2@w)-large**2@w)
    grad=max(0.,-np.min((points-small)@(2*w*small)))
    gap=max(0.,np.max(((points-large)**2+points**2)@w)-large**2@w)
    violations=max(abs(w@large-mean),abs(w@small-mean))
    for v in (small,large):
        changes=np.diff(np.r_[v,1.])
        scaled=np.diff(np.r_[v*x**2,1.])
        violations=max(violations,np.max(changes),-np.min(scaled),
                       np.max(v-hi),np.max(lo-v))
    return len(points),err,grad,gap,violations


def main():
    gen=np.random.default_rng(927050)
    data=[]
    for n in [3,4,5,6]:
        for pins in [0,1,2]:
            rows=np.array([trial(gen,n,pins) for _ in range(100)])
            data.append((n,pins,100,int(rows[:,0].sum()),*rows[:,1:].max(axis=0)))
    out=Path(__file__).resolve().parents[1]/"results"
    out.mkdir(exist_ok=True)
    with (out/"vertex.csv").open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow("dimension pins trials vertex_visits max_error gradient_violation remainder_violation feasibility".split())
        w.writerows(data)
    err=np.max(np.array(data)[:,4:],axis=0)
    print(sum(row[2] for row in data),"slices",sum(row[3] for row in data),"vertex visits")
    print("numerical discrepancies",err)
    assert np.max(err)<2.e-9
    print("all checks passed")


if __name__=="__main__":
    main()
