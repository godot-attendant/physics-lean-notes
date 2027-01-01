"""Independent binomial formula, rational series and high precision Bessel check."""
from fractions import Fraction as F
from math import prod, comb, ceil
from pathlib import Path
import csv
import mpmath as mp

OUT=Path(__file__).resolve().parents[1]/"results"
mp.mp.dps=85
c=F(19,20)
h=F(1,100000)
q,r,s=1-2*h,c+(1-c)*h,c-(1+c)*h


def leg(l,t):
    # Rodrigues in product form, separate from the three-term recursion in Lean.
    a,b=t.numerator,t.denominator
    return F(sum(comb(l,k)**2*(a-b)**(l-k)*(a+b)**k for k in range(l+1)),(2*b)**l)


def amplitude(l):
    x=28
    term=F(x**(l-1),prod(range(1,2*l+2,2)))
    val=l*term
    for i in range(1,65):
        term*=-F(x*x,2*i*(2*l+2*i+1))
        val+=(l+2*i)*term
    return val,abs((l+128)*term)


def num(f):
    return mp.mpf(f.numerator)/f.denominator


def bessel(l,x):
    return mp.sqrt(mp.pi/(2*x))*mp.besselj(l+mp.mpf(".5"),x)


def run():
    OUT.mkdir(exist_ok=True)
    data=[]
    total=0
    moments=[mp.mpf(0)]*6
    for l in range(1,201):
        Q,R,S,T=[leg(l,t) for t in (q,r,s,c)]
        response=1-Q-R+(S if l<=20 else 0)
        a,e=amplitude(l)
        charge=ceil(10**9*(2*l+1)*(a*a*response+abs(response)*e*(2*abs(a)+e)))
        total+=charge
        d=mp.diff(lambda x:bessel(l,x),mp.mpf(28))
        assert abs(num(a)-d)<=num(e)+mp.mpf("1e-75")*abs(d)
        w=(2*l+1)*d*d
        for i,k in enumerate((1,Q,R,(S if l<=20 else 0),response,(T if l>20 else 0))):
            moments[i]+=w*num(F(k))
        data.append([l,mp.nstr(d,16),mp.nstr(w*num(response),16),charge,total])
    assert mp.mpf(moments[4])<=num(F(total,10**9))<-.0219
    d,b,p,q0,signal,jump=moments
    lag=max(abs(p+q0)-d-b,abs(p-q0)-d+b,0)
    cap=(max(abs(p+q0)-d-b,0)+max(abs(p-q0)-d+b,0))/2
    print(total,*[mp.nstr(x,20) for x in moments+[lag,cap]])
    with (OUT/"certificate.csv").open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["degree","bessel_derivative","contribution","upper_nano","cumulative_upper_nano"])
        writer.writerows(data)
    with (OUT/"line.csv").open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["d","b","p","q","signal","jump","diagonal","cross_max"])
        writer.writerow([mp.nstr(v,25) for v in moments+[lag,cap]])


if __name__=="__main__":
    run()
