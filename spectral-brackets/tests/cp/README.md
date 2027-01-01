# Paired CP2K scalar tests

[Selector at the tested revision](https://github.com/cp2k/cp2k/blob/bdec97139b70671225d02575614feeaa9cce1e11/src/rpa_gw.F#L4726) · [Boundary variant](clip.inc) · [Fortran driver](fit.f90) · [Checks](check.py)

Run these commands from the package root with GNU Fortran on PATH. An ASCII-only, writable path is advisable with MinGW. A private temporary directory is created under the working directory and removed automatically. Python uses the standard library here.

```sh
python tests/cp/check.py --examples
python tests/cp/check.py --save regenerated
```

[build.py](build.py) retrieves six public files from CP2K commit `bdec97139b70671225d02575614feeaa9cce1e11` and verifies the SHA-256 digest of each. For offline use, add `--source PATH` pointing to a tree with the exact bytes at the same relative paths, including LF line endings. An unmodified source archive works. The optional `FC` environment variable can supply the GNU Fortran executable path.

## Isolation boundary

- The test compiles the upstream kinds, physical constants, double-double arithmetic and Nevanlinna modules. It extracts the Padé fit, scalar evaluation, slope and Newton routines and the complete nested selector from `src/rpa_gw.F`. Extracted line ranges are recorded in the build script. The first executable preserves those routines. The second changes only the local declarations and wide-loop body of the selector.
- [support.f90](support.f90) supplies the value of pi and inert timers. Optional diagonalization for Pick diagnostics and the unused exact-RPA branch in [header.inc](header.inc) stop execution if called. The sixth file, `gw_utils.F`, is checked for provenance, with window voting reviewed independently.
- The driver synthesizes the analytic scalar correlation self-energy directly at eight positive imaginary frequencies. It follows the unoccupied-state convention with zero Fermi and Hedin shifts. Fit index 0 denotes an explicit two-parameter Padé control. Indices 1, 2 and 3 denote six-, seven- and eight-point Nevanlinna fits. All three must be solvable to pass.
- Local and wider searches use the configured radii. A separate scan centered on the known second solution with 3 meV radius checks that it can be recovered. The test requires the main and control roots to be found, matches reported flags to a geometric oracle and requires the two versions' printed energies, weights and residuals to agree. It also enforces margins against the analytic data.
- No full RPA response, time-frequency transformation, basis-set calculation, MPI band aggregation, production molecule or slab is run. The input model is exactly causal. The numerical continuation of that model need not have a purely discrete real spectrum. The analytic theorem does not assert that every computed fit is lossless.

## Data

[examples.csv](../../results/examples.csv) gives one line per example and fit. Energies, signed offsets and residuals use eV. `center` is the actual search center. `root0` and `root1` are the local and independent control returns. `Z0` and `Z1` are their slope-derived weights. The last columns denote the two flags. [geometry.csv](../../results/geometry.csv) retains one line per sweep input, after agreement across the four evaluation paths. [window.json](../../results/window.json) gives summary counts and largest deviations.

The 2,400 sweep inputs deliberately probe cell boundaries. The control with local weight 0.55 ensures a lighter competitor does not cause a wider flag. Exact ties are excluded. Clipping solves the tested coverage issue. It cannot guarantee arbitrary real-axis completeness or settle floating-point ownership of tied endpoints.
