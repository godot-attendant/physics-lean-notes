"""Exact rational checks on translated Green functions and geometric selectors."""
from fractions import Fraction as F
from itertools import product
from random import Random


def Q(z,w,atoms):
    return 1-sum(a/(1-z/d) for a,d in atoms)


def check():
    rng=Random(749406)
    n=passes=out=0
    for A,B,k in product(range(1,6),range(1,6),range(1,19)):
        w=F(k,19)
        for _ in range(8):
            # Nonuniform satellite locations and rational probabilities.
            count=rng.randrange(1,9)
            weights=[rng.randrange(1,11) for _ in range(count)]
            atoms=[(F(x,sum(weights))*(1-w),
                    rng.choice([-A,B])*F(rng.randrange(6,61),6)) for x in weights]
            mu=sum(a/d for a,d in atoms)
            u=(1-w-B*mu)*A/(A+B)
            v=1-w-u
            assert u>=0 and v>=0 and -u/A+v/B==mu
            extremal=[(u,-A),(v,B)]
            tilt=w*(B-A)-A*B*mu
            g=min(A,B)
            t=g*w*F(rng.randrange(1,100),100)
            for z in [-t,t,-A*F(14,15),B*F(14,15),F(0)]:
                q=Q(z,w,atoms)
                lo=Q(z,w,extremal)
                assert lo*(A+z)*(B-z)==w*A*B+tilt*z-z*z
                assert q*(A+z)*(B-z) == w*A*B+tilt*z-z*z + sum(
                    a*z**2*(1+A/d)*(1-B/d)/(1-z/d) for a,d in atoms)
                m=mu/(1-w)
                assert lo <= q <= (w-z*m)/(1-z*m)
                if z:
                    assert q==z*(w/z+sum(a/(z-d) for a,d in atoms))
            x,y=Q(t,w,atoms),Q(-t,w,atoms)
            zl=2*t/(t/y+t/x)
            ql=((w*g)**2-t*t)/(w*g*g-t*t)
            assert 0<ql<=zl<w
            assert w*(w-zl)*g*g <= (1-zl)*t*t
            tau=F(1,50)
            assert (ql>tau)==((1-tau)*t*t<w*(w-tau)*g*g)
            D2=(1-zl)*t*t/(w*(w-zl))
            assert D2>=g*g and t*t<w*w*D2
            assert (w*w*D2-t*t)/(w*D2-t*t)==zl
            n+=1
            passes+=int(ql>tau)

    for d,r,i in product(range(1,11),range(1,9),range(1,40)):
        h=F(d,1000)
        center=F(r,2)
        x=F(i,40)*h
        a=center-x
        b=a+h
        skipped=(a+b)/2<center
        assert skipped==(x>h/2)
        if skipped:
            assert 0<b-center<h/2
        out+=int(skipped)
    print(f"{n} finite spectra, {5*n} point checks, {passes} strict guarantees at 0.02")
    print(f"{10*8*39} seam geometries, {out} straddlers skipped")
    # A single physical weight can pass or fail the strict cut solely by the stencil.
    w,g,t=F(21,1000),F(1),F(1,100)
    z=((w*g)**2-t*t)/(w*g*g-t*t)
    assert z<F(1,50)<w and t<w*g
    print(f"strict-cut witness: w={w}, finite difference={z}")

if __name__=="__main__":
    check()
