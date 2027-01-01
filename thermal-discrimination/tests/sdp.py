"""Full complex tester SDP. No phase-covariance constraints enter the optimization."""
import csv
from collections import Counter
import warnings
import cvxpy as cp
from cases import OUT,cases,landmarks,difference,from_cirq_choi,np
from solver import calculate

R=cp.Variable((2,2),hermitian=True)
H=cp.Variable((4,4),hermitian=True)
Y=cp.kron(np.eye(2),R)
D=cp.Parameter((4,4),hermitian=True)
problem=cp.Problem(cp.Maximize(cp.real(cp.trace(D@H))),
                   [cp.trace(R)==1,Y-H>>0,Y+H>>0])
settings={"CLARABEL":{"tol_gap_abs":1e-8,"tol_gap_rel":1e-8,"tol_feas":1e-8},
          "SCS":{"eps":1e-7,"max_iters":100000}}
samples=[*landmarks(),*cases(512)]
with (OUT/"sdp.csv").open("w",encoding="ascii",newline="") as stream:
    writer=csv.writer(stream,lineterminator="\n")
    writer.writerow(["case","solver","prior","formula","primal","abs_error","min_eigenvalue",
                     "trace_error","status","warnings"])
    for solver,opts in settings.items():
        errors=[]
        residuals=[]
        states=Counter()
        warn=Counter()
        for name,A,B,r in samples:
            D.value=difference(A,B,r)
            value=calculate(from_cirq_choi(A),from_cirq_choi(B),r).assisted
            with warnings.catch_warnings(record=True) as events:
                warnings.simplefilter("always")
                primal=problem.solve(solver=solver,warm_start=False,**opts)
            warn.update(str(a.message)[:100] for a in events)
            assert problem.status in ("optimal","optimal_inaccurate")
            ep=min(np.linalg.eigvalsh(Y.value+sign*H.value)[0] for sign in (-1,1))
            tr=abs(np.trace(R.value)-1)
            err=abs(primal-value)
            errors.append(err)
            residuals.append(max(-ep,tr))
            states.update([problem.status])
            writer.writerow([name,solver,*[format(i,".12g") for i in (r,value,primal,err,ep,tr)],
                             problem.status,len(events)])
        print(solver,len(errors),dict(states),dict(warn),flush=True)
        print(f"max error {max(errors):.7g}, max primal infeasibility {max(residuals):.7g}")
        assert max(errors)<2e-6 and max(residuals)<2e-6
