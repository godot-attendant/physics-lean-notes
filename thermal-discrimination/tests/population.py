"""Independent fixed-energy SDPs and finite flagged linear programs."""
import csv
import itertools
import warnings
import cvxpy as cp
from scipy.optimize import linprog
from cases import OUT,cases,landmarks,difference,assisted,bare,np

Z=cp.Parameter((4,4),hermitian=True)
X=cp.Parameter(nonneg=True)
T=cp.Variable((4,4),hermitian=True)
R=cp.Variable((2,2),hermitian=True)
Y=cp.kron(np.eye(2),R)
prob=cp.Problem(cp.Maximize(cp.real(cp.trace(Z@T))),
                [cp.trace(R)==1,R[0,0]==X,Y+T>>0,Y-T>>0])
grid=np.linspace(0,1,257)
eq=np.array([np.ones_like(grid),grid])
errs=[]
pres=[]
viol=[]
hits=[]
notices=[]
review=[]
with (OUT/"population.csv").open("w",encoding="ascii",newline="") as f:
    wr=csv.writer(f,lineterminator="\n")
    wr.writerow(["case","x","assisted","primal","best_grid_flags","lower_bound","status"])
    for n,(name,A,B,r) in enumerate(itertools.chain(landmarks(),cases(256,991))):
        J=difference(A,B,r)
        x=grid[1+(73*n+127)%255]
        Z.value=J
        X.value=x
        with warnings.catch_warnings(record=True) as events:
            warnings.simplefilter("always")
            primal=prob.solve(solver="CLARABEL",warm_start=False)
        notices.extend(str(t.message)[:60] for t in events)
        assert prob.status in ("optimal","optimal_inaccurate")
        fixed=assisted(J,x)
        errs.append(abs(primal-fixed))
        pres.append(max(abs(np.trace(R.value)-1),abs(R.value[0,0]-x),
                        *[-np.linalg.eigvalsh(Y.value+sgn*T.value)[0] for sgn in (1,-1)]))
        values=np.array([bare(J,t) for t in grid])
        lp=linprog(-values,A_eq=eq,b_eq=[1,x],bounds=(0,None),method="highs",
                   options={"primal_feasibility_tolerance":1.e-9,"dual_feasibility_tolerance":1.e-9})
        assert lp.success
        a,c,b,d=np.real(J.diagonal())
        U=max(0.,abs(J[0,3])**2-max(a*d,0))
        lower=min(U**2,2*U*(abs(b)+abs(c)))*(x*(1-x))**2/2
        viol.append(max(0.,lower-fixed-lp.fun))
        if lower==0.:
            hits.append(abs(fixed+lp.fun))
        wr.writerow([name,*[format(t,".12g") for t in (x,fixed,primal,-lp.fun,lower)],prob.status])
        if prob.status!="optimal" or events:
            second=prob.solve(solver="SCS",eps=2e-9,max_iters=200000,warm_start=False)
            assert prob.status=="optimal" and abs(second-fixed)<2.e-7
            review.append((name,primal,fixed,second,prob.status))
for row in review:
    print("independent recheck",row)
print("population SDP and LP",len(errs),"worst SDP discrepancy",format(max(errs),".7g"))
print("max constraint violation",format(max(pres),".7g"),"warnings",len(notices))
print("max grid separation violation",format(max(viol),".7g"))
print("computed zero-bound matches",len(hits),"max LP difference",format(max(hits),".7g"))
assert max(errs)<2e-6 and max(pres)<2e-6 and max(viol)<1.e-8 and max(hits)<1.e-8
