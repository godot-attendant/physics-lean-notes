# Physics notes with Lean proofs

Independent working papers on theoretical and computational physics, with Lean 4 proofs and small experiments that test the models against numerical calculations.

**10 studies** · **253 proof modules** · **1,527 audited statements** · Lean and mathlib 4.36.0

[Reproduction guide](REPRODUCE.md) · [Integrity and replay checker](verify.py) · [Checksums](SHA256SUMS)

Each title opens a study guide. Each **Scope** link compares the result with earlier work and identifies assumptions that limit its use. The studies are independent. No simulation dependencies are required to read or check the proof files.

## Quantum dynamics and electronic structure

| Study | Result in its model | Evidence |
| --- | --- | --- |
| **[Three windows for a quantum reference](thermal-discrimination/)** <br> [PDF](thermal-discrimination/paper/main.pdf) · [Scope](thermal-discrimination/POSITION.md) | For a fixed phase-covariant qubit channel pair, reference assistance can win on at most three prior intervals. A thermal pair attains three. | [Lean](thermal-discrimination/Probe/Three.lean) · [309 statements](thermal-discrimination/Audit.lean) <br> [Rational norm test](thermal-discrimination/DUAL.md) |
| **[Floquet rates and diagonal noise](floquet-dephasing/)** <br> [PDF](floquet-dephasing/paper/main.pdf) · [Scope](floquet-dephasing/POSITION.md) | Four ordered coefficients determine the minimax error of independent projector rates for one real diagonal jump. | [Lean](floquet-dephasing/Thermal/Conclusion.lean) · [93 statements](floquet-dephasing/Audit.lean) <br> [Rate optimizer](floquet-dephasing/tests/optimizers.py) |
| **[Quasiparticle roots on a finite grid](spectral-brackets/)** <br> [PDF](spectral-brackets/paper/main.pdf) · [Scope](spectral-brackets/POSITION.md) | A sharp bracket probability for finite positive spectra. A synthetic two-peak example exposes a missed flag at the join of two scans. | [Lean](spectral-brackets/Lehmann/Probability.lean) · [125 statements](spectral-brackets/Audit.lean) <br> [Fortran controls](spectral-brackets/tests/cp/README.md) |

## Statistical mechanics and particle dynamics

| Study | Result in its model | Evidence |
| --- | --- | --- |
| **[Two overlapping Metropolis swaps](overlapping-swaps/)** <br> [PDF](overlapping-swaps/paper/main.pdf) · [Scope](overlapping-swaps/POSITION.md) | On one interacting four-state orbit, prescribed single-move marginals admit different sharp rate limits for stationarity and detailed balance. | [Lean](overlapping-swaps/Alloy/Rates.lean) · [162 statements](overlapping-swaps/Audit.lean) <br> [Query sampler](overlapping-swaps/tests/sampler.py) |
| **[Held drag with a stored half kick](held-drag/)** <br> [PDF](held-drag/paper/main.pdf) · [Scope](held-drag/POSITION.md) | Rotating two stable resistance axes can destabilize a two-mass exchange even with an empty initial force cache. | [Lean](held-drag/Impulse/Classification.lean) · [173 statements](held-drag/Audit.lean) <br> [Two builds](held-drag/tests/fork/README.md) |
| **[Closed particle paths in a cylindrical projector](modal-continuity/)** <br> [PDF](modal-continuity/paper/main.pdf) · [Scope](modal-continuity/POSITION.md) | One four-step path at fixed angle has normalized circulation 1/256. A position-only charge telescopes on it. | [Lean](modal-continuity/Modal/Meridian.lean) · [80 statements](modal-continuity/Audit.lean) <br> [Isolated stencils](modal-continuity/tests/result.json) |

## Astrophysics and gravitation

| Study | Result in its model | Evidence |
| --- | --- | --- |
| **[Light from an unresolved halo](hidden-halo/)** <br> [PDF](hidden-halo/paper/main.pdf) · [Scope](hidden-halo/POSITION.md) | For a capped radial profile with specified slope inequalities, determine all second moments compatible with an enclosed mass. | [Lean](hidden-halo/Halo/Range.lean) · [231 statements](hidden-halo/Audit.lean) <br> [Three pixel scales](hidden-halo/APERTURE.md) |
| **[When a multipole cutoff changes with angle](velocity-switch/)** <br> [PDF](velocity-switch/paper/main.pdf) · [Scope](velocity-switch/POSITION.md) | A four-direction contrast removes constant and bulk-flow terms yet gives a negative variance under a published angular truncation rule. | [Lean](velocity-switch/Sky/Certificate.lean) · [161 statements](velocity-switch/Audit.lean) <br> [Catalog control](velocity-switch/results/catalog.csv) |
| **[Excision with delayed horizon reports](delayed-excision/)** <br> [PDF](delayed-excision/paper/main.pdf) · [Scope](delayed-excision/POSITION.md) | An optimal guarantee for a spherical Vaidya model. A three-hold example lasts seven time units where uniform spacing permits six. | [Lean](delayed-excision/Excision/Physical.lean) · [163 statements](delayed-excision/Audit.lean) <br> [Adaptive trees](delayed-excision/tests/README.md) |

## Discretization and transport

| Study | Result in its model | Evidence |
| --- | --- | --- |
| **[Between mixed quadrature points](mixed-grid-extrema/)** <br> [PDF](mixed-grid-extrema/paper/main.pdf) · [Scope](mixed-grid-extrema/POSITION.md) | Sharp excursions for tensor degrees one and two. A bilinear field passes eight strict sample checks and reaches 1.3 at a vertex. | [Lean](mixed-grid-extrema/CellGrid/Sharp.lean) · [30 statements](mixed-grid-extrema/Audit.lean) <br> [Vertex test](mixed-grid-extrema/tests/vertex.py) |

## Reproduce one result

Run the first command from this checkout with Python 3.10 or later. It checks the distributed files and recorded audits. The remaining commands require [Elan](https://github.com/leanprover/elan) and Git and perform a fresh Lean check in the chosen study.

```sh
python -B verify.py
cd mixed-grid-extrema
lake exe cache get
cd ..
python -B verify.py --lean --jobs 2 mixed-grid-extrema
```

## Reading the results

- **Proofs.** Each study contains a local Lake project, the manuscript and its LaTeX source, a declaration audit and per-module kernel replay records. The counts exclude the import-only library roots.
- **Experiments.** The tests range from exact finite calculations to numerical optimizations and isolated routines compiled from pinned revisions. The study guide specifies which parts of a solver were exercised.
- **Prior work.** The research comparison was revisited on 1 January 2027. Citations, relevant open discussions and direct comparisons are in each study. Index coverage, terminology and inaccessible material limit the search.

These are AI-assisted research drafts published by [godot-attendant](https://github.com/godot-attendant) for independent checking. They have not been peer reviewed. A Lean proof establishes a statement under its formal hypotheses. Priority, the correspondence to a physical system and any proposed change to an upstream project require separate evaluation. The projects cited here have not endorsed these notes.
