# Quasiparticle roots on a finite mesh

[Collection](../README.md) · [Scope and prior work](POSITION.md) · [Two-root control](SEAM.md)

[Paper](paper/main.pdf) · [Probability theorem](Lehmann/Probability.lean) · [Weight inference](Lehmann/Observe.lean) · [CP2K controls](tests/cp/README.md) · [Prior work](evidence/README.md)

This independent AI-assisted study started with [CP2K issue 6697](https://github.com/cp2k/cp2k/issues/6697#issuecomment-7313037402). The discussion already identified a spectral-range problem. The wider fit and wider search were implemented upstream in [PR 6734](https://github.com/cp2k/cp2k/pull/6734). We study the resolution and coverage of this search. No modification of a CP2K checkout is required.

## A small reproducer

The local peak is at 1 eV and has spectral weight 0.25. Another peak at 2.502 eV carries 0.75. In a test with a single causal pole of the self-energy, the original selector at [bdec97139b70](https://github.com/cp2k/cp2k/blob/bdec97139b70671225d02575614feeaa9cce1e11/src/rpa_gw.F#L4925) skips the cell containing the stronger solution. A local change that clips cells at the search boundaries recovers the wider flag. The selected energy is unchanged.

| Offset of starting energy | Separation | Original multi-solution flag | With clipping |
| ---: | ---: | :---: | :---: |
| −6 meV | +1.502 eV | No | Yes |
| −3 meV | −1.502 eV | No | Yes |
| −6 meV | +5.002 eV | Yes | No |
| −2 meV | +1.502 eV | Yes | Yes |

The third row tests a root just past the requested upper limit. Three nested Nevanlinna fits plus one explicit Padé control agree in every row. These are synthetic scalar calculations, with no GW100 or full crystal simulation. [Examples](results/examples.csv) · [Sweep summary](results/window.json) · [Per-case flags](results/geometry.csv)

## Sharp finite-spectrum results

A normalized scalar Green function has a target pole of weight $w$ and no other poles closer than $A$ on the left or $B$ on the right. A clear cell contains the root strictly inside it, with the regularized Green function positive throughout. For step $0<h\le\min(A,B)$ and a uniformly shifted grid the worst clear probability is

$$
\frac{1}{h}\max\left(0,\min\left\{h,wA,wB,2\sqrt{wAB}-h\right\}\right).
$$

The bound is attained with at most three levels. Equal translations spaced by $h/K$ are optimal among $K$ fixed shifts scanning their original cells separately. Their all-phase guarantee requires $h/K$ strictly smaller than the numerator above.

If the central-difference weight is $0<z<1$ at an exact target, the half-width is $0<t<g$ and both endpoint residual signs pass the test with a symmetric gap bound $g$, the exact set of true weights is

$$
z<w\le\frac{z+\sqrt{z^2+4(1-z)(t/g)^2}}{2}.
$$

Every member has a two-level realization. Gap bounds must hold for the underlying spectrum. The spacing of detected roots by itself cannot establish them. Continuous spectra and finite linewidths require additional analysis.

## Check the formalization

Run from this study directory with the pinned Lean 4.36.0 and Lake environment.

```sh
lake exe cache get
lake build Lehmann
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

[Audit.lean](Audit.lean) covers all 125 named theorems. The [axiom log](checks/axioms.txt) lists their transitive dependencies and the [replay log](checks/replay.txt) records the 20 source modules and the top-level import. The replay script uses one process per module and permits lowering the concurrency to one.

| Result | Lean entry |
| --- | --- |
| One spectrum extremizes every point in the gap | [same_moment](Lehmann/Extremal.lean) |
| A mesh works at every interior phase | [all_phases_iff](Lehmann/Sharp.lean) |
| Measurability, probability and finite extremizer | [minimax_attained](Lehmann/Probability.lean) |
| Fixed shifts and lower bound against arbitrary placements | [staggered_iff](Lehmann/Stagger.lean), [no_better_phases](Lehmann/Gaps.lean) |
| Central slope, strict filter and exact inverse | [bias_bounds](Lehmann/Bias.lean), [cutoff_all](Lehmann/Threshold.lean), [measured_set](Lehmann/Observe.lean) |
| Coverage and synthetic example | [clip_iff](Lehmann/Join.lean), [half_open_seam](Lehmann/Witness.lean) |

These are statements about finite sums, real intervals and exact arithmetic. The proof checks neither the entire Fortran executable nor floating-point rounding.

## Run the experiments

The exact script uses only Python. A separate matrix check uses NumPy. Building the figures requires ReportLab and the PDF requires Tectonic. The [Fortran driver](tests/cp/README.md) needs GNU Fortran and either public source downloads or a local copy of the pinned files. The tested versions are Python 3.14.3, NumPy 2.4.3, GNU Fortran 16.2.0 and ReportLab 4.4.10.

```sh
python tests/exact.py
python tests/arrows.py
python tests/cp/check.py --examples
python tests/cp/check.py
python paper/figures.py
cd paper
tectonic main.tex
```

The rational check uses 3,600 spectra and 3,120 interval geometries. The independent matrix check diagonalizes 7,200 arrowhead matrices and tests 172,800 phases. The paired Fortran check compares four evaluation paths on 2,404 inputs. The sweep is concentrated on window edges. Its counts are unsuitable for estimating failure rates in a database.

The included checksums in `SHA256SUMS` refer to the distributed files. Rebuilding a PDF can change its bytes through timestamps or font versions.
