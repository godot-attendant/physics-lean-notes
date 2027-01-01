# When two Metropolis swaps overlap

[Collection](../README.md) · [Scope and prior work](POSITION.md)

[Working paper](paper/main.pdf) · [Lean library](Alloy.lean) · [Callback sampler](tests/sampler.py) · [Testing](#reproduce-the-tests) · [Prior work](SEARCH.md)

**Independent AI-assisted research draft for godot-attendant** &nbsp; | &nbsp; 1 January 2027

Two disjoint alloy swaps can change the electron density at a common atom. What can a sampler decide using the two energy differences from one initial configuration? We ask for the same marginal flip probabilities as isolated lazy Metropolis updates with attempt rates $p,q$.

The motivating [LAMMPS discussion](https://github.com/lammps/lammps/issues/5016#issuecomment-7191357795) separates read-only candidate evaluation from deciding which swaps may coexist. Its [reference branch](https://github.com/Zheng-QianChen/lammps/blob/0c1eb892a880786f5c21b4534fa440cd16045995/doc/src/fix_atom_swap.rst#L278-L303) already uses conflict distances. This work analyzes a possible extension to overlapping trials. It is independent of the upstream project.

## Main results

Use positive unnormalized weights $a,b,c,d$ in order $00,10,01,11$. For a known orbit-wide bound $B$ on the absolute mixed energy, put $r=\exp(-\beta B)$ and $\lambda=\min(p,q)$. Assume a fixed pair of commuting involutions, a four-state orbit and fixed rates across its rows. Statements about all squares allow arbitrary positive fields with $rbc\le ad$ and $rad\le bc$.

| Information and requirement | Exact result | Main proof |
| --- | --- | --- |
| Current and adjacent weights, no additional information, at least two possible odds | All universal stationary rules have zero double flux. Feasibility is $p+q\le1$. | [Impossibility](Alloy/Impossibility.lean) |
| All four weights, stationary | Feasibility is $p+q\le1+r$. | [Rates](Alloy/Rates.lean) |
| All four weights, reversible | Feasibility is $p+q\le1+\lambda r$. | [Rates](Alloy/Rates.lean) |
| Optional joint query, reversible at $p+q=1+\lambda r$ | Minimum worst query probability is $2\lambda r(1-r)$. | [Optimum](Alloy/Optimum.lean), [Adaptive](Alloy/Adaptive.lean) |
| Independent acceptances from the same initial state, $pq>0$ | Exact iff $ad=bc$. The mean energy strictly rises in one step from equilibrium on every interacting square. | [Sign](Alloy/Sign.lean), [Heating](Alloy/Heating.lean) |

The no-query theorem already holds with just two distinct prescribed positive odds across the instances. A known single odds value determines the missing corner. Auxiliary information, such as a cached interaction or a particular restricted energy family, may bypass the theorem. An equilibrium-preserving kernel can be reducible.

The paper also proves a finite path test for choosing the reversible policy, a sharp three-piece query envelope for a fixed policy, a batch heating theorem for quadratic increments, and an embedding-energy error bound. A three-body parity example can cool. The numerical studies include original LAMMPS energy evaluations and parameterized synthetic potentials.

## Try the sampler

From this study directory, run `python -i tests/sampler.py` and evaluate the following. Bits 1 and 2 identify the two accepted swaps. In this example a single draw below $2/3$ requires no evaluation of the joint state.

```python
from fractions import Fraction as F

calls = []
def missing():
    calls.append("queried")
    return F(1, 4)

for draw in [F(1, 4), F(7, 8)]:
    print(sample(F(1), F(1, 2), F(2, 3), F(2, 3), F(1, 2), F(1, 3), draw, missing))
print(calls)
```

Here $b,c,d$ are relative weights with current weight one. The final coefficient $s$ before the uniform draw must satisfy $0\le s\le\lambda r$ and $p+q\le1+s$. The pre-query bounds in [sampler.py](tests/sampler.py) use only $b,c,p,q,r,s$. The caller must guarantee the band even on draws that never call the callback. A valid bound alone does not cover floating-point rounding or exponential underflow. The exact experiment uses rational numbers.

## Check the mathematics

The project pins Lean and Mathlib 4.36.0. With elan, Git and Python available, run these commands from this directory.

```sh
lake exe cache get
lake build Alloy
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

The separate [audit](checks/axioms.txt) lists 162 named results across 33 modules. The standard principles appearing in it are `propext`, `Classical.choice` and `Quot.sound`. The [replay report](checks/replay.txt) records a successful invocation of Lean's own `replayFromImports` for each module and the root, in separate processes. Replay is relative to the imported libraries. It is not an independent proof checker.

## Reproduce the tests

The recorded environment used 64-bit Windows, CPython 3.14.3, NumPy 2.6.0, SciPy 1.18.1, LAMMPS 2025.7.22.4.0 (library version 20250722), and ReportLab 4.4.10. Use a compatible LAMMPS installation that includes MANYBODY, the matching MPI runtime and the original AlCu table. Run with one MPI process and one OpenMP thread. Use a working directory with a portable ASCII path for native file readers.

```sh
python -m pip install numpy==2.6.0 scipy==1.18.1 reportlab==4.4.10
python -m pip install lammps==2025.7.22.4.0
python -B tests/kernels.py --save build/observed
python -B tests/energies.py --save build/observed
```

If the potential is outside the Python package, supply `--table /path/to/AlCu.eam.alloy`. Its expected SHA-256 is `02ac4b7c6189b1ab94d5d542dadb1e6217e92fa26533af40b84f07dde5c421a1`. The program writes only to its temporary directory and the optional results directory. Other builds can differ in last-place numerical errors or in which tied shortest path is returned.

| Check | Saved result |
| --- | --- |
| 1,920 raw LPs, 8,505 rational rows, 512 enumerated batch kernels and three parity controls | [kernels.json](checks/kernels.json) |
| 45 LP and path comparisons, including rational witness paths | [lattices.json](checks/lattices.json) |
| 348 four-state LAMMPS energy tables, 1,392 frozen energy evaluations | [energy.json](checks/energy.json) |
| Individual physical rows | [Isolated](checks/isolated.csv), [fcc](checks/fcc.csv), [separated](checks/disjoint.csv) |

Each CSV reports the count of shared sites, signed local interaction, curvature bound, disagreement with full-energy subtraction, total crossed knots, two fixed-policy query probabilities, independent heating and variation defect, and the four reference energies. Energies use eV. The energy test uses no physical time integration. The Python spline calculation is floating-point evidence. Lean proves the mathematical inequality and the single-cell identity under their formal hypotheses.

## Rebuild the paper

Run `python -B paper/figures.py`, then `cd paper` and `tectonic --keep-logs main.tex`. The checked version used Tectonic 0.17.0. Figures use the CSV records in `checks/`. [Source](paper/main.tex) and [vector plot code](paper/figures.py) are included. The archive also contains a file-level SHA-256 manifest.

This is a working paper for review. The search record gives the scope of the originality check. No priority, performance guarantee, endorsement, release or upstream defect is asserted.
