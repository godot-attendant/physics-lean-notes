"""Rational rate sweeps, exact cancellations and certified score enclosures."""
import csv
from pathlib import Path
from fractions import Fraction as Q
import random
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from rational import certify,fixed_interval
from solver import Channel,calculate

OUT=ROOT/"results"
OUT.mkdir(exist_ok=True)


def damp(p,u):
    return ((1-p)*(1-u*u),p*(1-u*u),u,0)


def leading(r,q):
    return 224851*r*r-213736*r+24624 if q==0 else (
        28015*r*r-16468*r+2304 if q==1 else 14165*r*r-17148*r+4864)


def hot_band(r):
    if r<=Q(4,23) or r>=Q(36,47):
        return leading(r,0)<0
    return leading(r,1 if r<Q(64,145) else 2)>0


def tight(cert,bits=96):
    for lo,hi in [cert.assisted,cert.bare]:
        assert 0<=lo<=hi<=1+Q(1,2**bits) and hi-lo<=Q(1,2**bits)
    if cert.strict:
        assert cert.assisted[0]>cert.bare[1]
    else:
        assert cert.assisted[0]<=cert.bare[1] and cert.bare[0]<=cert.assisted[1]


def example():
    P=damp(Q(11,20),Q(9,10))
    S=damp(Q(19,20),Q(4,5))
    marks={Q(i,100) for i in (0,14,18,25,29,39,40,44,45,50,75,78,90,100)}
    marks.update([Q(4,23),Q(36,47),Q(64,145),Q(1316,3107),Q(1964,3793)])
    pts={Q(i,4096) for i in range(4097)}|marks
    signs=[]
    with (OUT/"rational.csv").open("w",encoding="ascii",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(["prior","margin","strict","free_lo","free_hi","bare_lo","bare_hi",
                    "fixed_half_lo","fixed_half_hi","strict_fixed","fixed_half_lower_bound"])
        for r in sorted(pts):
            cert=certify(P,S,r)
            tight(cert)
            assert cert.strict==hot_band(r)
            if not signs or cert.strict!=signs[-1]:
                signs.append(cert.strict)
            if r in marks:
                w.writerow([r,cert.margin,int(cert.strict),*cert.assisted,*cert.bare,
                            *fixed_interval(P,S,r,Q(1,2)),int(cert.strict_fixed_interior),
                            cert.fixed_gap_coefficient/16])
    assert signs==[False,True,False,True,False,True,False]
    print("different baths",len(pts),"rational priors",len(marks),"exported enclosures")


def common():
    examples=0
    comparisons=0
    for u,v in [(Q(9,10),Q(4,5)),(Q(7,8),Q(1,8)),(Q(1,2),Q(1,3)),
                (Q(99,100),Q(98,100)),(Q(2,3),Q(1,17)),(Q(9,10),Q(89,100))]:
        critical=1/(1+u*v)
        for p in [Q(1,2),(Q(1,2)+critical)/2,critical,(critical+1)/2,Q(1)]:
            examples+=1
            P,S=damp(p,u),damp(p,v)
            alpha=v/(u+v)
            beta=(1-v*v)/(2-u*u-v*v)
            left=1-p*(1-u*u)
            right=1-p*(1-v*v)
            nodes={Q(i,512) for i in range(513)}|{alpha,beta}
            if p>critical:
                L=(right+v)/(left+right+u+v)
                R=(v-right)/(u+v-left-right)
                hit=right/(left+right)
                assert 0<hit<L<alpha<R<beta<1
                nodes.update([hit,L,R,(L+alpha)/2,(R+alpha)/2])
            # A winning test on either side of the population cancellation.
            nodes.update([beta-Q(1,10**9),beta+Q(1,10**9)])
            fixed_signs=[]
            free_signs=[]
            for r in sorted(nodes):
                comparisons+=1
                c=certify(P,S,r,192)
                tight(c,192)
                jump=r*(1-u*u)-(1-r)*(1-v*v)
                det=r*(1-r)*(u-v)**2-p*(1-p)*jump**2
                fixed=det>0 and r!=alpha and r!=beta
                free=fixed and (p<=critical or r<L or R<r)
                assert c.strict_fixed_interior==fixed and c.strict==free
                if not fixed_signs or fixed!=fixed_signs[-1]:
                    fixed_signs.append(fixed)
                if not free_signs or free!=free_signs[-1]:
                    free_signs.append(free)
            expected=[False,True,False,True,False]+([True,False] if p>critical else [])
            assert fixed_signs==free_signs==expected,(p,u,v,fixed_signs,free_signs)
    print("common bath",examples,"pairs incl. equality",comparisons,"exact comparisons")


def complex_grid():
    rng=random.Random(5311)
    def channel():
        p=Q(rng.randrange(17),16)
        q=Q(rng.randrange(17),16)
        # Rational interior points with both signs and both phases.
        while True:
            re,im=Q(rng.randrange(-8,9),8),Q(rng.randrange(-8,9),8)
            if re*re+im*im<=(1-p)*(1-q):
                return p,q,re,im
    def fp(P):
        p,q,x,y=P
        return Channel(float(p),float(q),complex(x,y))
    largest=0.
    for _ in range(4096):
        A,B=channel(),channel()
        r=Q(rng.randrange(257),256)
        cert=certify(A,B,r)
        tight(cert)
        v=calculate(fp(A),fp(B),float(r))
        largest=max(largest,abs(v.assisted-float(cert.assisted[0])),
                    abs(v.bare-float(cert.bare[0])))
    assert largest<3e-13
    print("complex rational crossings 4096, maximum binary64 bias discrepancy",format(largest,".6g"))
    # Test absolute-precision refinement for extremely small radical terms.
    I=(0,0,1,0)
    for n in (30,120,300):
        z=Q(1,10**n)
        r=certify((0,0,z,0),(0,0,-z,0),bits=128)
        assert r.assisted[0]<=z<=r.assisted[1]
        assert not r.strict
    for args in [((1,0,1,0),I,"1/2"),(I,I,.5),(I,I,"3/2")]:
        try:
            certify(*args)
        except (TypeError,ValueError):
            continue
        raise AssertionError(args)


if __name__=="__main__":
    example()
    common()
    complex_grid()
