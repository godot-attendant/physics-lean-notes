"""An equal-prior finite-temperature regression for a general diamond norm."""
from fractions import Fraction as Q
from cases import chain,cirq,from_cirq_choi,assisted,bare
from solver import calculate
from rational import certify,fixed_interval

A=chain(cirq.generalized_amplitude_damp(.75,.84))
B=chain(cirq.generalized_amplitude_damp(.75,.91))
P=("21/100","63/100","2/5","0")
S=("91/400","273/400","3/10","0")
actual=calculate(from_cirq_choi(A),from_cirq_choi(B))
exact=certify(P,S)
norm=Q(1453,10400)
x=Q(19,52)
assert exact.strict and exact.assisted[0]<=norm/2<=exact.assisted[1]
a,b=fixed_interval(P,S,"1/2",x)
assert a<=norm/2<=b
assert abs(actual.ground_weight-float(x))<2.e-14
assert abs(2*actual.assisted-float(norm))<2.e-14
assert abs(assisted(A-B,float(x))-float(norm))<2.e-14
assert max(assisted(A-B,t) for t in (0.,.5,1.))<float(norm)
assert bare(A-B,actual.bare_ground_weight)<float(norm)
print("diamond norm",norm,"ground weight",x,"bare norm",format(2*actual.bare,".14g"))
for t in [0.,.5,1.,float(x)]:
    print(f"x = {t:.9f}   trace norm = {assisted(A-B,t):.12f}")

# The SDP below uses no special matrix pattern and optimizes the full weight.
import cvxpy as cp
import numpy as np
R=cp.Variable((2,2),hermitian=True)
H=cp.Variable((4,4),hermitian=True)
Y=cp.kron(np.eye(2),R)
sdp=cp.Problem(cp.Maximize(cp.real(cp.trace((A-B)@H))),
               [cp.trace(R)==1,Y-H>>0,Y+H>>0])
for solver,settings in [("SCS",{"eps":1e-9}),("CLARABEL",{})]:
    value=sdp.solve(solver=solver,warm_start=False,**settings)
    print(solver,sdp.status,format(value,".12g"),format(R.value[0,0].real,".9g"))
    assert abs(value-float(norm))<1e-7 and abs(R.value[0,0]-float(x))<2e-4
