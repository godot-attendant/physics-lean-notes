# Finite-temperature Floquet rates and optimal independent dephasing

[Collection](../README.md) · [Scope and prior work](POSITION.md)

[Research paper](paper/main.pdf) · [Main theorem](Thermal/Conclusion.lean) · [Exact optimizer](tests/optimizers.py) · [Sources and prior art](evidence/README.md)

This is an independent, AI-assisted research draft for review. The application comes from [QuTiP issue 2828](https://github.com/qutip/qutip/issues/2828#issuecomment-8025257180). All conclusions about the implementation refer to [one pinned Floquet solver](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/src/qutip/solver/floquet.py). No upstream change is implied.

## Which spectrum goes into the solver?

For a positive frequency ω, a Hermitian coupling and matched opposite harmonics, use the spectral density J and unsymmetrized power S from `BosonicEnvironment`. In units with ℏ and the Boltzmann constant equal to one, the two consistent prescriptions are

| Input to the callback | F(ω) | F(−ω) | Solver `w_th` |
| --- | --- | --- | --- |
| One-sided bare density | J(ω)/π | 0 | Bath temperature |
| Two-sided thermal power | S(ω)/(2π) | S(−ω)/(2π) | 0, with no positive `args["w_th"]` |

This is a statement about isolated **nonzero** spectral samples. `T` is the drive period. A nonzero thermal argument applied to thermal power adds an equal spurious rate to both directions. The [driven example](tests/test_floquet.py) predicts and measures a maximum population change of 0.04017495 on its 61-point grid.

At exactly zero, the code still evaluates F(0), while the occupation factor is set to zero. Write c = 2π F(0), s = S(0) > 0, and let d be the real diagonal of the zero harmonic. The individual projector channels give the coherence decay c(dᵢ²+dⱼ²)/2. One shared diagonal jump gives s(dᵢ−dⱼ)²/2. The shared jump is unchanged by a uniform real shift of d.

For three or more labelled levels, an adjustable nonnegative c can match every shared-jump rate precisely when d is constant or has at most one nonzero entry. With two levels a suitable c always exists. The [common-jump example](tests/common_jump.py) sets F(0) to zero and explicitly adds the shared dissipator in the Floquet basis. Its largest absolute tensor error across six driven cases was below 1.36e−14.

## Best independent projector approximation

Allow one nonnegative rate per level. Subtract the least entry of d and remove one labelled minimum 0 and one labelled maximum L. Let a and b be the smallest and largest remaining entries. Ties count, and a = b is allowed. For at least three levels, the smallest worst absolute coherence coefficient error is **s E / 2** with

$$
E=\max\left\{\frac{L^2-a^2-(L-b)^2}{3},\ \frac{b(L-a)}2,\
\frac{2[L(L-a)-(L-b)^2]}5,\ \frac{2[Lb-a^2]}5\right\}.
$$

The proof constructs attaining rates. Arbitrary nonnegative projector rates can be exact only if all but at most one of the labelled values coincide, and that condition suffices. A scalar callback is more restricted. The metric here compares generator coefficients on off-diagonal matrix units. It says nothing directly about worst trace distance after a long evolution.

```python
from optimizers import projectors, scalar  # from tests/

error, rates = projectors([0, 1, 2])
scalar_error, c = scalar([0, 1, 2])
print(error / 2, scalar_error / 2, c)    # 1/3 8/9 5/9
```

The optimizer uses `fractions.Fraction`. Inputs should be integers or rational values. It returns errors in twice-decay units. Its use of sorting is for clarity. A linear scan for the four extreme labels also suffices.

## Run the formal checks

Use elan, Git and Python 3 with the pinned Lean 4.36.0 toolchain and mathlib revision. Run from this study directory.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py
```

The [axiom audit](checks/axioms.txt) covers all 93 named theorems. The only dependencies reported are `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay](checks/replay.txt) uses the Lean distribution's `replayFromImports` separately for each of the 13 modules and the root. It shares the Lean implementation with the compiler.

| Claim | Formal entry points |
| --- | --- |
| Inversion, no thermal factor, two factors | [Basic](Thermal/Basic.lean) and [Sidebands](Thermal/Sidebands.lean) |
| Lindblad matrix entries and equivalence with the rate tensor | [Operators](Thermal/Operators.lean) and [Tensor](Thermal/Tensor.lean) |
| Exact matching of both frequency sectors | [Exact](Thermal/Exact.lean) and [Match](Thermal/Match.lean) |
| Sharp scalar minimum and uniqueness | [Scalar](Thermal/Scalar.lean) |
| Four lower bounds and attaining nonnegative allocation | [Geometry](Thermal/Geometry.lean), [Allocation](Thermal/Allocation.lean), [Optimal](Thermal/Optimal.lean) |
| Labelled levels, physical scaling and actual generator entries | [Levels](Thermal/Levels.lean), [Conclusion](Thermal/Conclusion.lean) |
| Four strictly active regions and rational benchmarks | [Examples](Thermal/Examples.lean) |

The source correspondence, continuum bath assumptions, secular approximation and floating-point calculations are outside Lean. The proofs take complex matrix entries, finite sample symmetries and explicit endpoint witnesses as data. Additional resonances, diagonal nonzero harmonics, a non-Hermitian coupling or correlated baths need further analysis.

## Reproduce the numerical evidence

The recorded run used Python 3.14.3. The commands below use a POSIX shell in a fresh environment. On Windows use `curl.exe` for the download. The test loader checks Git blob identifiers before executing the unmodified upstream file. The remaining QuTiP components come from its 5.4.0 wheel. The experiment does not modify the installation.

```sh
python -m pip install qutip==5.4.0 numpy==2.4.3 scipy==1.17.1 reportlab==4.4.10
mkdir -p build
curl -fLsS https://raw.githubusercontent.com/qutip/qutip/ba689c659183fff19889fd53017e9b69802c9385/src/qutip/solver/floquet.py -o build/floquet.py
python -B tests/test_floquet.py build/floquet.py --output build/reference.json
python -B tests/common_jump.py build/floquet.py --output build/common.json
python -B tests/check_bounds.py --output build/bounds.json
```

* [Rate and tensor record](tests/reference.json) covers 30 synthetic paired tensors, a qutrit, a driven qubit, and sparse-layout checks. The old wheel's layout differs from the pinned solver for some dimensions. The upstream fix predates this analysis.
* [Common-jump record](tests/common.json) compares an independent Bessel-function calculation to a driven solver tensor with mixed diagonal and off-diagonal coupling.
* [Optimization record](tests/bounds.json) contains 1,281 exact grid cases and 2,800 random rational cases checked with two independent LP formulations. [The check script](tests/check_bounds.py) uses seed 2828 and a numerical LP tolerance of 2e−8. Last digits may vary across systems.

## Rebuild the paper

Run `python paper/figures.py` from the root. It reads the checked-in [benchmark](tests/reference.json). Then run `tectonic main.tex` from `paper/`. [TeX source](paper/main.tex) and [figure code](paper/figures.py) are included. To rebuild the plots from a new run, place the regenerated benchmark at `tests/reference.json` in a separate working copy.
