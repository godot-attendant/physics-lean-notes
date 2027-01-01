"""Independent optimizations, random feasible probes, and published special cases."""
import csv
import itertools
from collections import Counter
from scipy.optimize import minimize_scalar
from cases import (OUT,cases,landmarks,difference,assisted,bare,np,cirq,from_cirq_choi,
                   choi,chain,gad,Channel)
from solver import calculate,from_difference,diamond_distance


def optimum(J):
    ans=minimize_scalar(lambda x:-assisted(J,x),bounds=(0.,1.),method="bounded",
                        options={"xatol":1.e-13,"maxiter":150})
    assert ans.success
    return max(-ans.fun,assisted(J,0.),assisted(J,1.))


def unassisted(J):
    # Independent Bloch-vector calculation. Only the norm of an affine
    # Bloch output needs a possible interior vertex of a quadratic.
    a,c,b,d=J.diagonal().real
    z2=abs(J[0,3])**2
    n=a-b+d-c
    alpha=n*n-4*z2
    beta=4*z2-2*n*(d-c)
    locations=[0.,1.]
    if alpha<0:
        locations.append(np.clip(-beta/(2*alpha),0.,1.))
    return max(bare(J,x) for x in locations)


def states(rng,J):
    M=rng.standard_normal((2,2))+1j*rng.standard_normal((2,2))
    M=M/np.linalg.norm(M)
    V=np.kron(np.eye(2),M)
    Z=V@J@V.conj().T
    probe=M@M.conj().T
    B=np.einsum("aibj,ij->ab",J.reshape(2,2,2,2),probe)
    return abs(np.linalg.eigvalsh(Z)).sum(),abs(np.linalg.eigvalsh(B)).sum()


def compare():
    rng=np.random.default_rng(1487)
    maxima=Counter()
    counts=Counter()
    n=0
    for name,A,B,r in itertools.chain(landmarks(),cases(8192)):
        n+=1
        P,Q=from_cirq_choi(A),from_cirq_choi(B)
        z=calculate(P,Q,r)
        J=difference(A,B,r)
        x,y=z.ground_weight,z.bare_ground_weight
        assert 0<=x<=1 and 0<=y<=1
        def bound(tag,err,eps=3.e-12):
            assert abs(err)<eps,(name,tag,err,r,z)
            maxima[tag]=max(maxima[tag],abs(err))
            counts[tag]+=1
        bound("attained",assisted(J,x)-z.assisted)
        bound("bare_attained",bare(J,y)-z.bare)
        bound("bare_vertex",unassisted(J)-z.bare)
        if n<=1069:
            bound("direct_search",optimum(J)-z.assisted,2.e-10)
        bound("roundtrip",max(abs(A-choi(P)).max(),abs(B-choi(Q)).max()))
        alt=calculate(Q,P,1-r)
        bound("label_swap",max(abs(alt.bare-z.bare),abs(alt.assisted-z.assisted)))
        R,S=from_cirq_choi(A[::-1,::-1]),from_cirq_choi(B[::-1,::-1])
        reverse=calculate(R,S,r)
        bound("level_swap",max(abs(reverse.bare-z.bare),abs(reverse.assisted-z.assisted)))
        a,b=states(rng,J)
        bound("violations",max(0,a-z.assisted,b-z.bare,z.bare-z.assisted,
                               z.assisted-1,abs(2*r-1)-z.bare))
        if z.assisted-z.bare>1e-10:
            assert z.strict
        if not z.strict:
            bound("flag_false",z.assisted-z.bare)
    for key in sorted(counts):
        print(f"{key:18s} {counts[key]:5d} {maxima[key]:.5g}")
    print("samples",n)


def known():
    # Pereira and Pirandola (2021), Eqs. 39 and 40, divided by two.
    e=0.
    for i,j in itertools.product(range(101),repeat=2):
        u,v=i/100,j/100
        P,Q=Channel(0.,1-u*u,u),Channel(0.,1-v*v,v)
        exact=abs(u*u-v*v) if u+v>=1 else abs(u-v)/(2-u-v)
        e=max(e,abs(exact-diamond_distance(P,Q)))
    print("equal-prior damping cases",101**2,"maximum error",format(e,".6g"))
    assert e<1e-12
    for u in [0.,.1,.5,.9,1.]:
        for p in [0.,.25,.5,.75,1.]:
            P=from_cirq_choi(gad(p,u))
            assert max(abs(P.up-(1-p)*(1-u*u)),abs(P.down-p*(1-u*u)),abs(P.coherence-u))<1e-12
    I=from_cirq_choi(chain(cirq.I))
    for t in np.linspace(-3.,3.,79):
        Z=from_cirq_choi(chain(cirq.rz(t)))
        assert abs(Z.coherence-np.exp(-1j*t))<1e-13
        assert abs(diamond_distance(I,Z)-abs(np.sin(t/2)))<1e-13
    invalid=[lambda:from_cirq_choi(chain(cirq.bit_flip(.1))),
             lambda:from_cirq_choi(np.eye(2)),
             lambda:from_cirq_choi(chain(cirq.I)/2),
             lambda:from_cirq_choi(np.full((4,4),np.nan)),
             lambda:Channel(.6,.3,.9),lambda:Channel(-.1,.1,0.),
             lambda:calculate(I,I,1.01),lambda:from_difference(1j,0,0,1,0)]
    for test in invalid:
        try:
            test()
        except ValueError:
            continue
        raise AssertionError("Invalid data accepted")
    for m in (1e-150,1e-90,1.,1e90,1e150):
        ans=from_difference(0.,0.,0.,0.,1j*m)
        assert abs(ans.assisted/m-1)<3.e-15
    print("Cirq grids 25 + 79, invalid inputs",len(invalid),"scale checks 5")


def table():
    with (OUT/"fixtures.csv").open("w",encoding="ascii",newline="") as stream:
        wr=csv.writer(stream,lineterminator="\n")
        wr.writerow(["name","prior","assisted_bias","bare_bias","ground","bare_ground","success_gain"])
        for n,A,B,r in landmarks():
            z=calculate(from_cirq_choi(A),from_cirq_choi(B),r)
            wr.writerow([n,*[format(a,".15g") for a in (r,z.assisted,z.bare,z.ground_weight,
                         z.bare_ground_weight,max(0.,z.assisted-z.bare)/2)]])


if __name__=="__main__":
    known()
    compare()
    table()
