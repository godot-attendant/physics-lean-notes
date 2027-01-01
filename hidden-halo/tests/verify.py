"""Independent checks of shell reduction, allocation and grid threshold."""
import csv
import itertools
import math
from pathlib import Path
from random import Random

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from recover import F, recover, step_cube

out = Path(__file__).resolve().parents[1]/"results"
out.mkdir(exist_ok=True)


def check_fraction():
    r = recover(4,[(F(1,4),2)],F(3,2))
    assert (r.mass_interval,r.low,r.high,r.risk) == (
        (F(9,8),F(33,16)),F(27,11),F(15,4),F(19,91))
    for bad in [(0,[],None),(2,[(1,2)],None),
                (3,[(F(1,4),2),(F(1,2),3)],None),
                (3,[(F(2,3),2)],None),(3,[],3),(3,[(0,1)],None),
                (2,[(F(1,4),2),(F(1,4),1)],None)]:
        try:
            recover(*bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    assert recover(1,[],1).risk==0
    assert recover(1000,[],2).high == 2001
    assert recover(2,[(F(1,2),2)],2).risk==0


def integrals(result,high):
    alloc = result.high_alloc if high else result.low_alloc
    total = [0.,0.]
    for s,e in zip(result.shells,alloc):
        pts=s.breaks(e,high)
        # Evaluate density directly on each analytic piece, without gain formulas.
        for power in [1,2]:
            def integrand(x):
                return 3*x*x*s.density(x,e,high)**power
            v = quad(integrand,pts[0],1.,points=pts[1:-1],epsabs=2.e-11,
                     epsrel=2.e-11,limit=180)[0]
            total[power-1] += float(s.outer)**3*v
    return total


def enumerate_allocations(r):
    # Vertex of a box intersected with one equality: at most one free coordinate.
    cap = np.array([float(s.capacity) for s in r.shells])
    coef = np.array([2*float(s.root)**2*float(s.k) for s in r.shells])
    target = float(r.mass-r.mass_interval[0])
    base = float(sum(s.base_light for s in r.shells))
    n = len(cap)
    best,count = -1.,0
    for j in range(n):
        for v in itertools.product([0.,1.],repeat=n-1):
            x=np.array((*v[:j],0.,*v[j:]))*cap
            z=target-x.sum()
            if -1.e-12<=z<=cap[j]+1.e-12:
                x[j]=max(0.,min(cap[j],z))
                best=max(best,base+coef@x)
                count+=1
    assert count
    # Solve the lower bound using one global Lagrange multiplier.
    def allocation(k):
        return [float(s.scale)*max(0.,min(2.-2./float(s.k),2.-2.*float(s.root)/k))
                for s in r.shells]
    hi=float(r.shells[-1].root*r.shells[-1].k)
    if r.mass==r.mass_interval[1]:
        k=hi
    elif r.mass==r.mass_interval[0]:
        k=1.
    else:
        k=brentq(lambda y:sum(allocation(y))-target,1.,hi,xtol=1.e-14)
    low=base+sum(4.*float(s.root)**2*x/(2-x/float(s.scale))
                 for x,s in zip(allocation(k),r.shells) if x)
    err = max(abs(low/float(r.low)-1),abs(best/float(r.high)-1))
    return count,err


def test_random():
    gen=Random(8817301)
    worst=0.
    highest=0.
    vertices=0
    total=768
    for case in range(total):
        x,y=F(1),F(1)
        nodes=[]
        for i in range(case%7):
            k=gen.choice([F(1),F(11,10),F(5,4),F(4,3),F(3,2)])
            u=gen.choice([F(1,2),F(3,4),F(4,5),F(9,10),F(1)])
            if k==u==1:
                u=F(1,2)
            x*=u/k
            y*=k
            nodes.append((x,y))
        L=y*gen.choice([1,2,4,10])
        a,b=recover(L,nodes).mass_interval
        m = a+(b-a)*F(gen.randrange(101),100)
        gen.shuffle(nodes)
        v=recover(L,nodes,m)
        num,err=enumerate_allocations(v)
        vertices+=num
        highest=max(highest,err)
        for high in [False,True]:
            mm,qq=integrals(v,high)
            worst=max(worst,abs(mm/float(m)-1),abs(qq/float(v.high if high else v.low)-1))
    print("allocation cases",total,"vertex visits",vertices,
          "max relative difference",highest,"reintegrated",worst)
    assert max(worst,highest)<2.e-10


def table():
    # f(x)=min(64^2,1/x), all samples and exact moments rational.
    cap=64
    m=F(3,2)-F(1,2*cap**4)
    q=3-F(2,cap**2)
    rows=[]
    def add(Y):
        nodes=[(1/y**2,y) for y in Y]
        p=recover(cap,nodes,m)
        u=recover(cap,nodes)
        assert p.low<=q<=p.high and u.low<=p.low<=p.high<=u.high
        rows.append([len(nodes),*map(float,[m,q,p.low,p.high,p.risk,u.risk])])
    add([])
    for n in [1,2,3]:
        add([F(2**(i*6//n)) for i in range(1,n+1)])
    for n in [1,2,4,8,16,32,64]:
        add([2**j*F(n+i,n) for j in range(6) for i in range(1,n+1)])
    with (out/"cusp.csv").open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow("samples M true_Q low high with_mass_risk unrestricted_risk".split())
        w.writerows(rows)
    for row in rows:
        print(row[0],*(f"{x:.7g}" for x in row[3:]))


def grid():
    rows=[]
    checks=0
    for n in (1,2,5,10,20,50,100,250,500,750,950):
        t=F(n,1000)
        k=(1+t)*(2-t)/((1-t)*(2+t))
        y=step_cube(t)
        def gap(z,a):
            return (1+t)*(1+(3*a**4-4*a**3)*z)-(1-t)*(4*a-3-z*a**4)
        assert y*k**3<1 and gap(y,k)==0 and gap(F(999,1000)*y,k)<0
        for i in range(501):
            a=1+(k-1)*F(i,100)
            if y*a**3<=1:
                assert gap(y,a)>=0
                checks+=1
        u=float(y)**(1/3)
        bins=math.ceil(-math.log(10)/math.log(u))
        assert F(1,1000) >= y**bins and F(1,1000) < y**(bins-1)
        rows.append((float(t),float(k),u,bins))
    with (out/"grid.csv").open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(["t","root_ratio","radius_ratio","per_decade"])
        w.writerows(rows)
    print("rational grid checks",checks)


if __name__=="__main__":
    check_fraction()
    grid()
    table()
    test_random()
    print("all checks passed")
