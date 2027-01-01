# Reproducing a study

Every study is a self-contained Lake project with a pinned toolchain and dependency manifest. Check one study at a time. A short, writable path using ASCII characters helps on Windows. No proof build needs a simulation package.

## 1. Check the downloaded files

Use Python 3.10 or newer. Run from the top of the checkout.

```sh
python -B verify.py
```

This offline command checks SHA-256 digests, the names and dependencies in the recorded axiom queries, and the recorded list of replayed modules. It also compares declaration names using the source conventions in this collection. The source scan is a consistency check. The full Lean rerun is the stronger test.

The top-level manifest covers the collection files and each study's manifest. Each study manifest covers the distributed contents of its directory except the manifest itself. Generated local files are ignored. Line endings are preserved by `.gitattributes`. Use a clean checkout to test the distributed version. If you make edits, invoke the individual study commands directly instead of comparing your changes to the original digests.

## 2. Rebuild one Lean project

Install Git and [Elan](https://github.com/leanprover/elan). With the selected toolchain and mathlib available, a typical run from this repository is

```sh
cd mixed-grid-extrema
lake exe cache get
cd ..
python -B verify.py --lean --jobs 2 mixed-grid-extrema
```

Substitute any study directory from the [index](README.md). Prepare each selected project's dependencies first. The first Lake invocation may fetch Lean, pinned source repositories and mathlib caches. Separate project directories can take substantial disk space. The `--jobs` setting controls concurrent module replays. Set it to 1 on a memory-constrained machine.

For a manual run in that example directory, the equivalent project commands are

```sh
lake build CellGrid
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 2
```

The study README identifies its own library name. The packaged checker calls Lean's `replayFromImports` in a separate process per module, including the root import. This avoids relying on a single long-lived replay process. The counts in the index exclude the import-only root and `Audit.lean`. Named results are the theorems and lemmas listed in the corresponding `Audit.lean`.

The only foundational dependencies accepted in those logs are `propext`, `Classical.choice` and `Quot.sound`. The checks depend on Lean, its kernel, the pinned imported libraries and the accuracy of the statements as models of the intended problem. A proof cannot establish that a solver, an input data file or an empirical assumption matches those statements.

## 3. Reproduce the experiments separately

Use the local study README to select an environment and the correct source versions. Keep Python environments separate when dependency pins differ. Some checks need C++, Fortran, Julia or software-specific Python packages. Several scripts obtain public source files or data, verify hashes and compile or execute test harnesses. Review those inputs and use an isolated environment. Scripts with offline options accept the same pinned files locally.

Run in a fresh working copy if you plan to regenerate numerical tables or PDFs. Numerical output can vary at the last digits across compilers, platforms and optimizers. PDF timestamps and toolchains can also affect the byte representation. Compare stated observables and tolerances when reproducing results.

## 4. Read the claim together with its scope

Start with the study's `POSITION.md`, then read the hypotheses and the proof map in its README. Each study supplies a manuscript, source, an axiom ledger, a replay log and independent checks. The research notes are AI-assisted and unreviewed. Neither formal verification nor an unsuccessful literature search establishes priority, physical applicability or upstream acceptance.
