# Delayed horizon reports and safe excision

[Collection](../README.md) · [Scope and prior work](POSITION.md)

[Paper](paper/main.pdf) · [Lean development](Excision.lean) · [Prior work](PRIOR-WORK.md) · [Experiments](tests/README.md)

What is the longest evolution that can be protected using a fixed number of delayed horizon observations? This project studies that question on spherical slices of an ingoing Vaidya spacetime. It is an independent mathematical benchmark motivated by [SpECTRE issue 6928](https://github.com/sxs-collaboration/spectre/issues/6928). The maintainers already identified the timescale issue and proposed [a relative-gap setting](https://github.com/sxs-collaboration/spectre/pull/7100).

## Result

On $t=v-r$ slices assume $F=2M$ is positive and has secant slopes in $[0,g/(1+g)]$. The spherical marginal surface then has radius $H(t)=F(t+H(t))$ with secant slopes in $[0,g]$, and every positive history in this class can occur. Use a cut with $\alpha H\le E\le\beta H$, with $0<\alpha<\beta<1$.

There are at most $N$ open-loop commands. The first delayed observation is included. Each command obeys a speed limit $U$ and runs for at least $m$ units, except that the final command can be shorter. Observations have fixed age $\ell$. For the latest report $R$ define

$$
c=\alpha g,\quad v_*=\min(c,U),\quad L=c-v_*,\quad
A=\alpha(R+g\ell),\quad W=\beta R-A,\quad J=E-A.
$$

For a ready state $0\le J\le W$ and a requested time $T\ge0$, the following conditions are necessary and sufficient.

$$
LT\le J,\qquad T\le\frac Wc\sum_{i=0}^{N-1}(v_*/c)^i,\qquad
(cT\le W\ \lor\ LT+v_*m\le W).
$$

The whole calendar can be fixed at the outset. On each interval of length $d$ the command is a constant velocity $\min(U,(\beta R-E)/d)$ computed at that update. This also keeps a strictly positive worst-case radial outflow margin. With the example in [Example.lean](Excision/Example.lean), intervals 1, 2 and 4 last seven units. Equal intervals last at most six.

A separate continuous-path theorem gives the minimum time to a specified relative gap under a bound on the instantaneous error. It uses a stationary cut and an exponential growth phase followed, if necessary, by a linear one. The public example cannot be explained simply by an error that stays under the gate. Its plotted magnitude increases well above that threshold.

## Check the proofs

From this directory, use the pinned Lean 4.36.0 toolchain and mathlib manifest.

```sh
lake exe cache get
lake build Excision
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

[Audit.lean](Audit.lean) queries all 163 named results. The [axiom log](checks/axioms.txt) and [replay log](checks/replay.txt) record the dependencies and per-module checks of 28 source modules plus the root import. Use a final argument of 1 for a serial replay.

| Question | Main Lean entry |
| --- | --- |
| Which horizon paths can a mass generate? | [compatible_iff_mass](Excision/Vaidya.lean) |
| What is the guarantee for arbitrary adaptive updates? | [feasible_iff](Excision/Strategy.lean), [safe_optimality](Excision/Physical.lean) |
| Is there one calendar for every global mass history? | [one_world](Excision/World.lean) |
| Can the characteristic margin be improved uniformly? | [attain_margin](Excision/SharpFlow.lean) |
| What fixes the optimal spacing on unchanged reports? | [quiet_rigidity](Excision/Rigidity.lean) |
| What can just two delayed readings exclude? | [trace_exclusion](Excision/Path.lean) |
| When can the drift hit its target? | [threshold_optimal](Excision/Threshold.lean), [physical_hit](Excision/Stitch.lean) |
| Could the rounded diagnostic imply a tiny error throughout? | [endpoint_rejection](Excision/Diagnose.lean) |

## Evidence and limits

The [experiment guide](tests/README.md) documents 1,060 independent adaptive tree programs, 21,910 trajectory checks, digitization of two endpoints and 2,248 calls per revision to isolated source routines. It also covers figure generation. The two versions are fixed to full commit IDs and SHA-256 digests. `SHA256SUMS` covers the distributed files.

The proofs assume the metric form, the round marginal-surface equation and the controller information model. They do not verify the Einstein equations, a complete generalized harmonic boundary system, a distorted binary map, the numerical tuner or any C++ build. The interval $[\alpha,\beta]$ is an illustrative geometric specification. Neither the plots nor the synthetic tests establish the cause of the upstream failures.
