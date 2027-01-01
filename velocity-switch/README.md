# The switched sky

[Collection](../README.md) · [Scope and prior work](POSITION.md)

**A radial-velocity covariance test with an exact four-direction certificate.** Companion to an independent, AI-assisted [working paper](paper/main.pdf). The calculation was motivated by [the proposed multipole cutoff in CCL #429](https://github.com/LSSTDESC/CCL/issues/429#issuecomment-411493618) and the [request for an independent benchmark](https://github.com/LSSTDESC/CCL/issues/429#issuecomment-849802954). No upstream change or impact on an existing scientific fit is asserted.

## Result in one minute

Use a common radius and one unit spectral weight at `k χ = 28`. For every direction pair with cosine `t`, sum

```text
Σ (2ℓ+1) j′ℓ(28)² Pℓ(t),  ℓ = 1, …, L(t)
L(t) = 20 for t < 0.95, 200 otherwise.
```

Set `h = 1/100000`, `c = 19/20`. Take the four directions

```text
a± = (√(1−h), 0, ±√h)
b± = (c√(1−h), √(1−c²)√(1−h), ±√h).
```

For order `a+, a−, b+, b−` the unit vector `v = (1,−1,−1,1)/2` annihilates all four constant and Cartesian templates. Its computed variance is −0.02190903209. Lean proves it is strictly below −0.0219 and remains negative on a nonempty frequency interval.

The [public catalog check](results/catalog.csv) gives **positive** minimum eigenvalues for both test spectra. [Deliberately clustered examples](results/clusters.csv) demonstrate why positivity is geometry dependent. The [redshift table](results/benchmark.csv) compares 532 inputs against the wide-angle reference. These are an accuracy fixture and a robustness test. No catalog likelihood has been fitted.

## Proof map

| Question | Entry point | Main declaration |
| --- | --- | --- |
| How is the jump exposed on a sphere? | [Jump](Sky/Jump.lean) | `Sky.split_negative` |
| Is the derivative real or a prescribed coefficient? | [Bessel](Sky/Bessel.lean) | `Sky.spherical_derivative` |
| What checks the finite integer computation? | [Certificate](Sky/Certificate.lean) | `Sky.total_negative` |
| How does the bound reach the physical covariance? | [Witness](Sky/Witness.lean) | `Sky.witness` |
| Can the power have positive width? | [Broad](Sky/Broad.lean) | `Sky.broadband` |
| How fast can the negative eigenvalue grow? | [Cloud](Sky/Cloud.lean), [Amplify](Sky/Amplify.lean) | `Sky.Cloud.universal`, `Sky.sharp` |
| Does a fixed diagonal load always work? | [Instability](Sky/Instability.lean) | `Sky.arbitrary_load` |
| What changes with unequal noise or ordered masks? | [Precision](Sky/Precision.lean), [Nested](Sky/Nested.lean) | `Sky.Cloud.product_safe`, `Sky.nested_jump` |
| Does a smooth transition with a plateau suffice? | [Rigidity](Sky/Rigidity.lean) | `Sky.plateau_witness` |
| How much editing is necessary? | [Repair](Sky/Repair.lean) | `Sky.joint_frontier` |
| Can the tail be tapered safely? | [Taper](Sky/Taper.lean), [Features](Sky/Features.lean) | `Sky.retain_iff`, `Sky.taper_positive` |

The article specifies the proof boundary. Harmonic addition, the plane-wave identity, the explicit analytic bandwidth and interpretation in physical units are given on paper. Numerical integrations and third-party floating point functions are independent executable checks.

## Build and audit

Use Lean and mathlib 4.36.0, with the included toolchain and Lake manifest. From this directory run

```sh
lake exe cache get
lake build Sky
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

[Audit.lean](Audit.lean) covers 161 named theorems across 33 source modules. [Recorded dependencies](checks/axioms.txt) use only the standard Lean foundations. [Replay](checks/replay.txt) checks every project module including the umbrella import in a fresh process per target. Use 1 in place of 3 for lower peak memory. The large integer decision uses `decide +kernel`. The artifact contains no precompiled dependency trees.

## Numerical checks

Tested on Windows with Python 3.14.3. Install [the numerical dependencies](tests/requirements.txt) in a dedicated environment. Run in a copy if you want to preserve the original CSV bytes.

```sh
python -m pip install -r tests/requirements.txt
python -B tests/run.py
```

The runner sets single-threaded BLAS and executes the five checks below. The last three fetch only [six pinned FLIP files](tests/upstream.py), verify their SHA-256 digests and extract selected function definitions from three modules. Review that loader before running. Alternatively supply the path to a matching local FLIP checkout as the only argument to `tests/run.py`. The original data and source are external. [FLIP license](https://github.com/corentinravoux/flip/blob/d86e8782c1800d1b17cd86ae6e4220c9362c7750/LICENSE).

| Script | Tables |
| --- | --- |
| [rational.py](tests/rational.py) | [Per-mode certificates](results/certificate.csv) and [line values](results/line.csv) |
| [repair.py](tests/repair.py) | [Repair frontier](results/repairs.csv) and 2,048 random signed-block LP checks |
| [clouds.py](tests/clouds.py) | [Frequency scan](results/scan.csv), [band averages](results/bands.csv) and [clusters](results/clusters.csv) |
| [benchmark.py](tests/benchmark.py) | [Redshift / cosine fixtures](results/benchmark.csv) for comparison to a second implementation |
| [catalog.py](tests/catalog.py) | [Two spectra and four kernel choices](results/catalog.csv) on the same 518 rows |

The catalog step is the longest and can take several minutes. The driver reports changed table hashes. Numerical thresholds in the scripts are the cross-platform checks. Different numerical libraries can change the last printed digits.

## Conventions

The redshift grid uses a flat background with matter fraction 0.3 for distances, fixed-time power and fixed `fσ8`. Radii are in Mpc/h. Catalog and benchmark covariances are in (km/s)². The inclusive reference contains the monopole. All columns headed `reference`, `L20`, `L200` and `switch` in the redshift table omit it. The `mm` table is deliberately used as a second positive input for a stress test. The `line` fixtures are dimensionless. The `r=0` placeholder in those rows indicates the lack of a separate physical radius, with `k χ` fixed instead.

The cluster variable `sigma_required` is a necessary load for one observed contrast only. A full catalog can require more. Clipping four entries on one quartet does not guarantee global positivity. The paper discusses global Gram tapers and the limits of local repair.

## Rebuild the paper

Use ReportLab 4.4.10, Tectonic and the supplied CSVs. Figure PDFs are also included.

```sh
python paper/figures.py
cd paper
tectonic main.tex
```

See the [literature and code search](SEARCH.md) for scope, prior results and novelty limits. `SHA256SUMS` covers the distributable files except the checksum listing itself. This draft is unaffiliated with the projects named above.
