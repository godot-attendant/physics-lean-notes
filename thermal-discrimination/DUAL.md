# One regression value without an optimizer

Two generalized amplitude damping channels with the same ground probability $p=3/4$ have damping probabilities $0.84$ and $0.91$. Write $J$ for the **unnormalized**, output-first Choi matrix of the first map minus the second. An independent rational dual witness $Y$ makes the diamond norm easy to verify.

$$
10400 J=\begin{pmatrix}
182&0&0&1040\\
0&-546&0&0\\
0&0&-182&0\\
1040&0&0&546
\end{pmatrix},
\qquad
10400 Y=\begin{pmatrix}
1271&0&0&413\\
0&546&0&0\\
0&0&182&0\\
413&0&0&907
\end{pmatrix}.
$$

Both $Y-J$ and $Y+J$ are positive semidefinite. Each has nonnegative diagonal entries, and the determinant of its only coupled block vanishes. The partial trace over the output is $(1453/10400)I$. By the [standard completely bounded trace-norm SDP](https://arxiv.org/abs/1207.5726) this is an upper bound on the norm.

For a direct check of that implication, take any input density matrix $\rho$ and let $K=I\otimes\sqrt{\rho}$. Since $-KYK\preceq KJK\preceq KYK$, tracing the upper and lower inequalities against the positive and negative spectral projectors of $KJK$ gives $\lVert KJK\rVert_1\le\mathrm{Tr}(KYK)=1453/10400$. Optimizing over purifications gives the same upper bound.

With the probe $\sqrt{x}\lvert00\rangle+\sqrt{1-x}\lvert11\rangle$ and $x=19/52$, the two singleton blocks contribute $413/10400$ to the trace norm. The remaining block has eigenvalues of opposite signs with gap $1/10$. Thus the upper bound is attained. Half the norm, $1453/20800$, is the convention often used for the distance. The maximally entangled probe gives a smaller norm of about $0.136519702521$.

Run `python tests/dual.py` to check the two witnesses with exact fractions. The [Lean certificate](Probe/Fixture.lean) proves the optimum by a separate scalar argument. [The numerical fixture](tests/fixture.py) constructs the channel pair in Cirq and solves the full optimization problem. The matrices above are a test case for the known SDP, with no claim of a new SDP formulation.
