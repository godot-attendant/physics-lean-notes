"""Resolved angular and spectral tests, with distinct transverse directions."""
from pathlib import Path
import sys
import csv
import numpy as np
from scipy.special import spherical_jn, eval_legendre
from scipy.optimize import brentq
from upstream import spectrum, weights

OUT=Path(__file__).resolve().parents[1]/"results"
c=.95
H=1.e-5
ell=np.arange(201)
P=lambda w,t:np.polynomial.legendre.legval(t,w)


def line(x):
    j=spherical_jn(ell[:,None],np.atleast_1d(x),derivative=True)
    w=(2*ell[:,None]+1)*j*j
    w[0]=0
    return w


def response(h):
    q,r,s=1-2*h,c+(1-c)*h,c-(1+c)*h
    return 1-eval_legendre(ell,q)-eval_legendre(ell,r)+(ell<=20)*eval_legendre(ell,s)


def csvout(stem,labels,rows):
    with (OUT/(stem+".csv")).open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(labels.split())
        for row in rows:
            w.writerow([v if isinstance(v,str) else f"{v:.12g}" for v in row])


def band():
    x=np.linspace(0.,80.,1601)
    a=line(x)
    switch=response(H)
    g=switch@a
    tail=eval_legendre(ell,c)*(ell>20)
    jump=tail@a
    unit=eval_legendre(ell,c-(1+c)*H)
    all200=(switch+unit*(ell>20))@a
    all20=(switch*(ell<=20))@a
    assert min(all20)>-1.e-12 and min(all200)>-1.e-12
    assert abs(float(g[560])+.02190903209166435)<2.e-13
    csvout("scan","x signed_contrast jump L20 L200",zip(x,g,jump,all20,all200))
    k=560
    while g[k]<0:
        k-=1
    l=560
    while g[l]<0:
        l+=1
    f=lambda x:float(switch@line(x)[:,0])
    print("nearby zeros",brentq(f,x[k],x[k+1]),brentq(f,x[l-1],x[l]))
    rows=[]
    for width in (.005,.25,.5,1,2,3,4,6,8,12,16,20):
        y,v=np.polynomial.legendre.leggauss(128)
        val=switch@line(28+width*y)@v/2
        y2,v2=np.polynomial.legendre.leggauss(96)
        check=switch@line(28+width*y2)@v2/2
        assert abs(val-check)<5.e-13
        rows.append([width,val])
    print("top hats",rows)
    csvout("bands","half_width mean_signal",rows)


def cluster(kind,r,w,h):
    # In increasing order of absolute height, with matching signs on each side.
    z=np.sqrt(h)*(1+np.arange(256)/25600.)
    a=np.sqrt(1-z*z)
    u,v=np.outer(a,a),np.outer(z,z)
    assert np.min(u-v)>c and np.min(c*u+v)>c and np.max(c*u-v)<c
    assert len(set(z))==256
    p=P(w,np.minimum(1.,u+v))
    q=P(w,u-v)
    r1=P(w,c*u+v)
    r2=P(w[:21],c*u-v)
    high=P(w,c*u-v)
    jump=P(w,c)-P(w[:21],c)
    t=np.sign(jump)
    D=p-q-t*(r1-r2)
    F=p-q-t*(r1-high)
    assert D.max()<0 and t==1
    assert abs(D[0,0]-response(h)@w)<max(w.sum(),1.)*1.e-10
    # Independent angular matrix at the first seven heights.
    m=7
    U=np.c_[a[:m],np.zeros(m),z[:m]]
    V=np.c_[c*a[:m],np.sqrt(1-c*c)*a[:m],z[:m]]
    flip=np.array([1.,1.,-1.])
    N=np.vstack([U,U*flip,V,V*flip])
    mu=np.clip(N@N.T,-1,1)
    K=np.where(mu>=c,P(w,mu),P(w[:21],mu))
    x=np.repeat([1.,-1.,-t,t],m)
    assert np.linalg.norm(x@N)<1.e-12 and x.sum()==0
    assert abs(x@K@x/(x@x)-D[:m,:m].sum()/m)<max(w.sum(),1.)*1.e-11
    e=max(np.abs(p-w.sum()).max(),np.abs(q-w.sum()).max(),
          np.abs(r1-P(w,c)).max(),np.abs(r2-P(w[:21],c)).max())
    data=[]
    for m in (1,4,7,10,20,32,40,50,64,80,100,128,144,146,150,160,200,256):
        val=D[:m,:m].sum()/m
        baseline=F[:m,:m].sum()/m
        assert val>=-(e*4+abs(jump))*m-1.e-6
        assert baseline>=-1.e-6 and val<0
        data.append([kind,r,h,m,4*m,jump,e,val,baseline,-m*abs(jump),np.sqrt(-val),
                     val+150**2 if kind!="line" else "",val+200**2 if kind!="line" else ""])
    print(kind,r,"J",jump,"eps",e,"largest",data[-1][7:11])
    return data


def run(cache):
    OUT.mkdir(exist_ok=True)
    band()
    data=cluster("line",0,line(28)[:,0],H)
    for kind in ("tt","mm"):
        k,p,f=spectrum(kind,cache)
        for r in (40.,80.,160.):
            w=line(r*k)@weights(k,p,f)
            data.extend(cluster(kind,r,w,1.e-9))
    csvout("clusters","power r h m N jump epsilon signal L200 leading sigma_required plus150sq plus200sq",data)


if __name__=="__main__":
    run(sys.argv[1] if len(sys.argv)>1 else None)
