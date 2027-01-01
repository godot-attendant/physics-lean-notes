# Stability of held drag with half-step memory

[Collection](../README.md) · [Scope and prior work](POSITION.md)

[Working paper](paper/main.pdf) · [Main Lean tests](Impulse/Classification.lean) · [Two solver builds](tests/fork/README.md) · [Sources and limits](evidence/README.md)

An independent AI-assisted study motivated by [LAMMPS issue 4892](https://github.com/lammps/lammps/issues/4892). Participants already discussed delayed loads and callbacks. We ask what the stored half kick does to stability when the resistance axes change. The proof concerns a deterministic two-mass exchange. Neither the full OpenLB solver nor the physics of the published settling runs is part of the theorem.

## What changes

A continuing velocity Verlet run can take its first half kick from the old load. Let `M` be the body mass, `F` the finite fluid mass, `h` the particle step and `N` the number of particle steps per exchange. A positive semidefinite resistance `D` is held through the force vector evaluated at the current slip. Write

$$
r=\frac{F}{2(M+F)},\qquad K=h(M^{-1}+F^{-1})D,\qquad
d=K(x+ry),\quad x'=x-Nd,\quad y'=d.
$$

Here `x` is the incoming drift velocity relative to the fluid and `y` is the previously stored normalized impulse. The reported integer-step slip is `x + r y`. With fixed step and block size up to `B`, all such slips stay bounded under arbitrary rotation of the principal axes and arbitrary eigenvalues in `[0,L]` for `D` exactly when

$$
h L\left(\frac{B+1}{M}+\frac{B}{F}\right)\le 2 .
$$

For fixed `N` and strictly positive dimensionless gains in `[α, β]`, put `a = (1/α + 1/β)/2`, `b = (1/α − 1/β)/2` and `w = max(√(ar), N/4)`. Under `a > r` and `N < 2(a+r)`, the boundary is

$$
b^2 \le (a+r-2w)(a+r+2w-N).
$$

The strict version characterizes universal decay. Both tests are sharp even starting with an empty cache. A fixed pair of principal gains suffices for the planar counterexamples.

### Thirty-two exchanges

The example takes `N=1`, `M=1`, `F=10` and gains `5/16` and `55/28`. The principal axes turn by `atan(2)` per exchange. Initial squared drift slip is 1.25.

| Load protocol | Final squared drift slip |
| --- | ---: |
| Rotating, zero initial load | 838.831834 |
| Fixed orientation, zero initial load | 0.000924101 |
| Rotating, half-step slip | 0.0000103754 |

Each fixed orientation is asymptotically stable. The same rotating sequence with a zero cache gives unbounded growth under integer-step sampling. A measured or reconstructed half-step velocity restores contraction in this example. If terminal position, integer velocity and cache must all match the fresh-load reference, at least three substeps are needed for a changed load. The [peak-optimal schedule](Impulse/Schedule.lean) gives the smallest possible normalized cap among scalar corrections along the old-to-new load difference. Applying it requires control at each force evaluation. Transient forces may change sign.

## Reproduce

### Lean 4.36.0

Use the pinned toolchain with Lake and mathlib. Run these commands from the root of this package.

```sh
lake exe cache get
lake build Impulse
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

All **173 named theorems** were audited in [Audit.lean](Audit.lean). The [axiom log](checks/axioms.txt) permits only the standard Lean dependencies. The [replay log](checks/replay.txt) reports a successful kernel replay for each of 24 modules and the top-level library from their imports. The three-worker argument can be lowered on machines with less memory.

| Question | Proof entry points |
| --- | --- |
| Which half kicks and momentum are stored? | [Stages](Impulse/Stages.lean), [Observables](Impulse/Observables.lean) |
| What if the block length changes? | [Window](Impulse/Window.lean), [Sharp](Impulse/Sharp.lean) |
| What if the spectral interval is known? | [Storage](Impulse/Contrast.lean), [Rate](Impulse/Decay.lean), [Criteria](Impulse/Criteria.lean) |
| Can both principal gains stay fixed? | [Endpoints](Impulse/Principal.lean), [Zero cache](Impulse/Restart.lean), [Classification](Impulse/Classification.lean) |
| Can every frozen system be stable? | [Example](Impulse/Cold.lean), [Frozen axes](Impulse/Frozen.lean), [Fresh clock](Impulse/Fresh.lean) |
| How small can the peak correction be? | [Moments](Impulse/Moments.lean), [Dual certificate](Impulse/Minimax.lean), [Terminal state](Impulse/Schedule.lean) |

The mathematical model is formalized over the reals. The interpretation of code stages, general diagonalization argument and actual floating-point trajectories are documented separately.

### Numeric and solver checks

Use a fresh Python environment and a single process. The recorded interpreter was Python 3.14.3. NumPy, SciPy and the solver distribution were loaded from isolated directories.

```sh
python -m pip install numpy==2.4.3 scipy==1.17.1
python tests/verify.py
python -m pip install lammps==2025.7.22.4.0
python tests/rigid.py
```

The solver distribution requires a compatible MPI runtime even for one process. On Windows the recorded build used the isolated x64 runtime library from conda-forge `msmpi-10.1.1-h10f94be_9`. Configure the runtime for your platform before importing the solver.

* [Closed formulas](tests/law.py) use only the Python standard library. [Independent checks](tests/verify.py) include 12,000 random exchanges, 6,000 co-rotating eigensystems, exact rational trajectories through 80 exchanges and 256 independent linear programs. Their [reference record](tests/reference.json) includes the errors.
* [Public build](tests/rigid.py) checks both the array and callback interfaces, 192 held blocks, 186 compensation blocks and their outgoing caches. The [orbit data](tests/orbits.csv) contain the two slip components, squared length and conserved momentum components. The final column records the maximum comparison error, with the matched squared length normalized by the larger of one and its magnitude. The [summary](tests/lammps.json) includes the tolerances' observed margins.
* [Original body-level fork](tests/fork/README.md) gives separate build and execution instructions. Its [history](tests/fork/history.csv) covers 4,041 microsteps, including 64 corrections and nonzero torques. Its two feedback trials compare directly with the public build.

Running the scripts without `--record` checks the saved data. The record flag regenerates the reference files. Tests cover free motion with the prescribed loads. Contacts, a resolving fluid, rotational stability and parallel synchronization are outside scope.

## Paper

The [LaTeX source](paper/main.tex) uses four vector figures. From this study directory run `python -m pip install reportlab==4.4.10` and `python -B paper/figures.py`, then run `tectonic main.tex` in `paper/`. The paper explains the sign conventions, the exact inequalities and the numerical experiments.
