# How bright can an unresolved dark matter halo be?

[Collection](../README.md) · [Scope and prior work](POSITION.md) · [Fixed aperture test](APERTURE.md)

[Paper (27 pages)](paper/main.pdf) · [Lean root](Halo.lean) · [Theorem audit](checks/axioms.txt) · [Replay](checks/replay.txt) · [Prior work](SEARCH.md)

An independent working paper and Lean 4 project motivated by [Gammapy #7091](https://github.com/gammapy/gammapy/issues/7091#issuecomment-7738954701). The paper asks which annihilation signals survive a given record of measurements. The upstream contributors developed the existing line integrator, the pixel-refinement proposal and their benchmarks. The new examples use synthetic profiles. They do not establish the accuracy of a particular astrophysical analysis.

## Main results

Take a normalized continuous density `f` on the unit radius with edge value one. Require `f` nonincreasing, `x² f` nondecreasing, and `f ≤ L²`. With volume means `M = 3 ∫ x² f` and `Q = 3 ∫ x² f²`, the complete feasible region is

$$
1\le M\le 3-2/L,\qquad \frac{3M-1}{3-M}\le Q\le 1+2L(M-1).
$$

- [Exact region](Halo/Range.lean) and [stability of both extremizers](Halo/Compare.lean). No uniform upper bound survives without a common cap at any fixed `1 < M < 3`.
- [Finite radial observations](Halo/Data.lean) and [recovery from a tracer](Halo/Recovery.lean). Clip a constant and an inverse-square law to the pointwise envelopes. Both optimizers fit the same tracer. Every intermediate second moment is attainable.
- [Exact angular weight](Halo/Angular.lean) and [perspective bound](Halo/Bias.lean). At finite distance, a mass observation and an integrated decay observation impose different constraints. The fixed-mass perspective enclosure can be conservative.
- [Adaptive queries](Halo/Query.lean), [relative minimax decision](Halo/Minimax.lean) and [worst reported mass](Halo/PeakRisk.lean). At `L = 1000, M = 2`, an unseen ball can have intrinsic output from 5 to 2001.
- [Sharp radial sampling step](Halo/Grid.lean). To guarantee 1% on every shell using only its endpoint densities, 116 equal logarithmic intervals per decade suffice, while 115 do not. This concerns integration in radius with exact density values.

## Try the exact rational bounds

The standalone [solver](tests/recover.py) needs only Python 3.10+ standard library. It accepts exact fractions and decimal strings. All radii and densities are normalized. **Supply square roots of densities**, including the cap. The unit edge is implicit. Each `--sample` takes the radius followed by the square root of density. Omit `--mass` to use only radial data. For example, these inputs specify cap 16, `f(1/4) = 4` and mass `3/2`.

```sh
python tests/recover.py --cap 4 --sample 1/4 2 --mass 3/2
```

The light bounds are `27/11` and `15/4`. Their harmonic mean `270/91` guarantees worst relative error `19/91`. The solver rejects inconsistent data instead of projecting to a nearby model. It implements the volume problem. The paper gives the scalar fits for a general common response.

## Rebuild the proofs

Use the checked-in toolchain and dependency lock with elan and Lake.

```sh
lake exe cache get
lake build Halo
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

The last command runs one Lean process per module, at most three concurrently. Use 1 for lower peak memory. The saved build checked 30 source modules and the root import. [Audit.lean](Audit.lean) checks every one of the 231 named theorems. The reported dependencies are within `propext`, `Classical.choice` and `Quot.sound`. The same Lean distribution provides the replay routine.

The formal modules use the namespace `Halo`. In the paper, a reference such as `Range.exact_region` means declaration `Halo.exact_region` in module `Halo.Range`. Terms are defined on the reals and restricted to the unit interval where specified. The physical volume change of coordinates is explained analytically. The one-dimensional angular substitution, bounds and interval integrals are machine checked. The map implementation, numerical algorithms and their correspondence to the formal definitions are outside the proof kernel.

## Reproduce the computations

A tested environment used CPython 3.14.3, NumPy 2.4.3, SciPy 1.17.1, mpmath 1.4.1, Astropy 8.0.3 and Gammapy 2.2. Use a clean virtual environment. From this study directory run

```sh
python -m pip install -r tests/requirements.txt
python -B tests/verify.py
python -B tests/vertex.py
python -B tests/maps.py
python -B tests/nfw.py
```

The first two checks run offline after dependency installation. The last two fetch a [pinned utils.py](https://github.com/gammapy/gammapy/blob/a2fba6e835577559d2fb683651c11763ff2cd86f/gammapy/astro/darkmatter/utils.py) and the [public implementation diff](https://github.com/gammapy/gammapy/issues/7091#issuecomment-7658678454). [versions.py](tests/versions.py) verifies three SHA-256 digests after LF normalization, checks the installed class body by AST, and loads the reviewed patched text in a separate namespace in memory. It refuses changed content. No installation is patched. A local cache directory as sole positional argument can provide `reference.py` and `comment.diff`. The latter is precisely the first diff block between the opening newline and the closing code fence, with context spaces intact.

- [verify.py](tests/verify.py) checks 768 allocation cases, direct reintegration, the [radial step](results/grid.csv), and a [capped-cusp convergence table](results/cusp.csv).
- [vertex.py](tests/vertex.py) builds 1,200 small independent linear constraint systems with 13,237 feasible vertex visits. See [results](results/vertex.csv).
- [maps.py](tests/maps.py) runs 48 complete small map calculations, including positive controls. The 30,730,352 density evaluations include both powers and both implementations. [Map table](results/maps.csv).
- [nfw.py](tests/nfw.py) runs 14 maps with the built-in NFW exterior. It first observes the unmodified sampling path, then constructs adversarial inner continuations matching edge density and mass. [Reference values](results/nfw.csv).
- [reference.py](tests/reference.py) implements a spherical series and independent analytic chord integrals. Tables report aperture values with lengths in kpc, after division of the library output by the kpc-to-cm conversion factor.

The NFW comparison preserves the contribution of the proposed refinement. On this synthetic four-pixel aperture the original model's error improves from −47.22% to −1.40%. The same code can still miss an unknown interior at radii below all probes. The bounded continuations are examples in the specified shape class, without a dynamical distribution-function constraint.

## Rebuild the paper

Use ReportLab 4.4.10 and Tectonic. The six vector figures are included. From this study directory

```sh
python -B paper/figures.py
cd paper
tectonic main.tex
```

The results tables are deterministic within the tested installation. Floating-point output, WCS and quadrature can vary across platforms. The package contains no third-party implementation source for redistribution. The research is an AI-assisted draft for review, with no claim of priority, endorsement or resolution of an upstream issue.
