"""Independent symmetric diagonalizations, bypassing the envelope constructions."""
import numpy as np
import math

def run(count=7200):
    gen=np.random.default_rng(840061)
    maxerr={"residue":0.,"difference":0.,"chord":0.,"phase":0.,"inversion":0.,"spectral":0.}
    def update(key,v):
        maxerr[key]=max(maxerr[key],float(v))
    nphase=0
    hit=0
    min_weight=1.
    max_weight=0.
    for trial in range(count):
        n=4+trial%9
        bare=np.cumsum(gen.uniform(.55,1.5,n-1))
        bare-=np.mean(bare)
        v=gen.uniform(.12,.65,n-1)
        ref=gen.uniform(-1.,1.)
        mat=np.diag(np.r_[ref,bare])
        mat[0,1:]=mat[1:,0]=v
        E,I=np.linalg.eigh(mat)
        weight=I[0]**2
        j=1+np.argmax(weight[1:-1])
        x=E[j]
        w=weight[j]
        min_weight=min(min_weight,w)
        max_weight=max(max_weight,w)
        A=x-E[j-1]
        B=E[j+1]-x
        assert E[j-1]<bare[j-1]<x<bare[j]<E[j+1]
        left,right=x-bare[j-1],bare[j]-x
        d=np.delete(E-x,j)
        y=np.delete(weight,j)
        mu=sum(y/d)
        C=w*(B-A)-A*B*mu
        diag=math.hypot(C,2*math.sqrt(w*A*B))
        L,R=(diag-C)/2,(diag+C)/2
        update("chord",max(L-left,R-right))
        assert w*A<=L+1e-12 and w*B<=R+1e-12
        g=min(A,B)
        h=gen.uniform(.04,1)*g
        def width(a,b):return max(0,min(h,a)-max(0,h-b))
        low=max(0,min(h,w*A,w*B,2*math.sqrt(w*A*B)-h))
        update("phase",max(low-width(L,R),width(L,R)-width(left,right)))
        # Sweep a fixed number of generic phases in each exact spectral cell.
        ph=(np.arange(24)+gen.uniform(.11,.89))*h/24
        xp=x-ph
        xn=x+h-ph
        def F(t): return ref+np.sum(v**2/(t[...,None]-bare),axis=-1)-t
        positive=(F(xp)>0)&(F(xn)<0)
        clear=(ph<left)&(h-ph<right)
        assert np.array_equal(positive,clear)
        nphase+=len(ph)
        hit+=int(np.sum(clear))
        # Compute a slope directly from the two self-energy calls.
        t=gen.uniform(.05,.99)*w*g
        zm=1/(1+sum(v**2/(x-bare)**2))
        z=2*t/(F(x-t)-F(x+t))
        q=lambda u: w+u*np.sum(y/(u-d))
        zp=2/(1/q(t)+1/q(-t))
        floor=((w*g)**2-t*t)/(w*g*g-t*t)
        ceiling=(z+math.sqrt(z*z+4*(1-z)*(t/g)**2))/2
        update("residue",abs(zm-w))
        update("difference",abs(zp-z))
        update("spectral",max(floor-z,z-w))
        update("inversion",w-ceiling)
    print("matrices",count,"phase checks",nphase,"captures",hit)
    print("range of selected weights",float(min_weight),float(max_weight))
    print("maximum errors or positive violations",maxerr)
    assert max(maxerr.values())<1e-9

if __name__=="__main__":
    run()
