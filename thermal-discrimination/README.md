# Three windows for a quantum reference

[Collection](../README.md) · [Scope and prior work](POSITION.md) · [Exact norm witnesses](DUAL.md)

[Paper](paper/main.pdf) · [Proof sources](Probe.lean) · [Related work](SEARCH.md) · [Cirq regression](tests/fixture.py) · [Exact calculator](rational.py)

One use of a phase-covariant qubit channel. Two hypotheses. How many times can an isolated quantum reference become strictly useful as the prior varies?

**At most three disjoint windows.** Two finite-temperature damping channels realize all three with gaps of positive length. In a second experiment the receiver gets a classical preparation record for free and the signal has a prescribed mean energy. The strict quantum advantage then has a different criterion. For two damping rates in a shared bath, the two comparisons cross the same temperature threshold.

This independent, AI-assisted working paper is prepared for godot-attendant. It has not been peer reviewed. The test case grew out of [quantumlib/Cirq #2183](https://github.com/quantumlib/Cirq/issues/2183). No upstream approval, integration or priority claim is implied.

## Try the exact test

Python 3.10+ with only the standard library suffices for this calculation.

```python
from fractions import Fraction as Q
from rational import certify, fixed_interval

# Up, down, real coherence, imaginary coherence
P = ("21/100", "63/100", "2/5", 0)
S = ("91/400", "273/400", "3/10", 0)
c = certify(P, S)
assert c.strict
lo, hi = c.assisted
assert 2*lo <= Q(1453, 10400) <= 2*hi
lo, hi = fixed_interval(P, S, "1/2", "19/52")
assert 2*lo <= Q(1453, 10400) <= 2*hi
```

Both maps use Cirq ground population 0.75, with damping probabilities 0.84 and 0.91. Their unweighted diamond norm is **1453/10400**, uniquely optimized in ground population at **19/52**. The [Lean certificate](Probe/Fixture.lean) reduces the bound to a single square. The maximally entangled probe and the best bare probe both fall short.

## Conventions

For prior `r`, let Δ = rP − (1−r)Q. The Choi matrix is output first, unnormalized, with diagonal `(a,c,b,d)` and corner `z`. For a single channel with excitation `s` and relaxation `t` the diagonal is `(1−s,t,s,1−t)`. A reference may bypass the unknown map. Only the signal carries an energy cost.

- `calculate` in [solver.py](solver.py) returns optimized biases. The optimal correct decision probability is `(1 + bias)/2`.
- `diamond_distance` returns half the ordinary diamond norm of the unweighted difference. At unequal priors `assisted` is the norm of the weighted difference.
- `from_cirq_choi` accepts only the specified qubit pattern with a small numerical tolerance. Use a general SDP for other channels.
- Boolean fields in the floating-point solver are approximate at cancellations, underflow and ties. For rational inputs use [rational.py](rational.py) with strings, integers or fractions. Its two sign tests are exact and its interval width defaults to at most 2⁻⁹⁶. The code is an implementation of the formulas. The proof is about real and complex numbers.

## Main results

| Setting | Statement | Lean source |
| --- | --- | --- |
| All priors | Full complex tester SDP and bare optimum, with attaining witnesses | [Orbit](Probe/Orbit.lean), [Reduction](Probe/Reduction.lean), [Single](Probe/Single.lean) |
| Free input | Necessary and sufficient gain criterion and no four alternating windows | [Advantage](Probe/Advantage.lean), [Three](Probe/Three.lean) |
| Two baths | Six exact algebraic boundaries and three windows under coefficient perturbations of 1/12500 | [Bands](Probe/Bands.lean), [Stable](Probe/Stable.lean) |
| Fixed mean | Positive gap against all finite preparation trees, including branch-specific measurements | [Record](Probe/Record.lean), [Budget](Probe/Budget.lean) |
| One bath | Two components at p(1+uv) ≤ 1 and three above it, for 1/2 ≤ p ≤ 1 and 0 < v < u < 1 | [Transition](Probe/Transition.lean), [Phase](Probe/Phase.lean) |
| One bath, cold side | Exact closed interval excluded by unrestricted optimization, single cancellation excluded inside it at a fixed interior mean | [Cold](Probe/Cold.lean) |

Here `p` is the environment ground probability. `u,v` are survival amplitudes, so the two damping probabilities are `1−u²` and `1−v²`. The fixed experiment imposes equality of the average signal energy. A mere upper limit changes the optimization.

The formal starting points are explicit scalar coordinate programs, positivity on all complex test vectors, physical coefficient inequalities, and finite binary lotteries. The standard connection of these objects to arbitrary-dimensional physical preparations is given in the paper. The interval-count theorems use alternating samples together with openness. The general result and the fixed-mean example do not concern adaptive multishot experiments.

## Reproduce the proofs

Use Lean and mathlib 4.36.0. Run from this study directory with Elan, Git and Python available.

```sh
lake exe cache get
lake build Probe
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

The 51 source modules contain 309 named results. All were checked for transitive dependencies on axioms. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. See the [transcript](checks/axioms.txt) and [replay log](checks/replay.txt). The [runner](checks/replay.py) calls Lean's `replayFromImports` for each module and the root in separate processes. The trailing integer limits concurrency. The dependency cache is excluded from the archive.

## Reproduce the numerical experiments

The calculator has no heavy dependencies. For the integration and optimization checks use the [tested versions](requirements.txt) in a fresh environment. Python 3.14.3 was used for the recorded run. A single BLAS thread was used for repeatability. Tests write their CSV files into `results/`.

```sh
python -m pip install -r requirements.txt
python tests/fixture.py
python tests/windows.py
python tests/validate.py
python tests/sdp.py
python tests/population.py
python paper/figures.py
cd paper
tectonic main.tex
```

| Check | Output |
| --- | --- |
| Rational signs, enclosures and 30 common-bath pairs | [rational.csv](results/rational.csv) |
| Cirq conversions, direct eigenvalue checks, damping regression | [fixtures.csv](results/fixtures.csv) |
| 557 unconstrained programs per solver | [sdp.csv](results/sdp.csv) |
| 301 fixed-population SDPs and 301 finite classical LPs | [population.csv](results/population.csv) |
| Exact command outputs, tolerances and one conditioning warning | [Validation](checks/VALIDATION.md) |

The single inaccurate status is retained and independently resolved using SCS. Floating solver traces may vary with platform and BLAS. The second solver and the finite LPs are numerical checks. The analytic certificate does not rely on solver precision.

## Project context

The [source and search record](SEARCH.md) identifies earlier results and limits on originality checks.
