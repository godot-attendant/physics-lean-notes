# Source map and prior-art record

Search and issue snapshot taken on 31 December 2026 UTC. The research began with [QuTiP issue 2828](https://github.com/qutip/qutip/issues/2828), open at the time of review. Its seven comments involved five distinct public accounts including the author. The [maintainer's latest reply](https://github.com/qutip/qutip/issues/2828#issuecomment-8025257180) on 24 December requested a convincing explanation. This is a live discussion, with [another contributor offering to investigate](https://github.com/qutip/qutip/issues/2828#issuecomment-7878511348).

## What was already known

* The [issue author](https://github.com/qutip/qutip/issues/2828#issuecomment-4475470103) already supplied a two-level test and identified the factor of 2π. The [closed documentation PR](https://github.com/qutip/qutip/pull/2853#issuecomment-4203194639) raised the remaining finite-temperature question. The [earlier alternative solver work](https://github.com/qutip/qutip/pull/2705) is a separate implementation.
* The [bath guide](https://qutip.readthedocs.io/en/stable/guide/environments/bosonic.html) fixes the convention for J. [Alicki, Gelbwaser-Klimovsky and Kurizki](https://arxiv.org/pdf/1205.4552#page=3) explain grouping in a periodic weak-coupling generator. [Lambert et al.](https://arxiv.org/abs/2412.04705) describe QuTiP 5. [Mickiewicz, Link and Strunz](https://arxiv.org/abs/2606.06341) study benchmark regimes and limitations, including behavior near resonances.
* [Schirmer and Solomon](https://arxiv.org/abs/quant-ph/0312231) address constraints on relaxation rates. [Fagnola et al.](https://arxiv.org/pdf/1811.11784#page=11) give the squared-distance law for Markovian dephasing. The comparison of a single shared fluctuation with independent fluctuations starts from that known geometry.
* A weighted one-centre problem includes the scalar callback fit. See [Megiddo](https://theory.stanford.edu/~megiddo/pdf/weight1.pdf). There is a much older literature on [uniform approximation by sums of functions of fewer variables](https://msp.org/pjm/1951/1-2/pjm-v1-n2-p04-p.pdf). [Eppstein and Wortman](https://arxiv.org/abs/0905.0283) study the star metric objective with multiplicative dilation. Here squared distances can violate the triangle inequality. The domain omits the diagonal, the two summands are tied by symmetry, and their entries must be nonnegative.

## Exact implementation checked

The commit is [ba689c659183fff19889fd53017e9b69802c9385](https://github.com/qutip/qutip/tree/ba689c659183fff19889fd53017e9b69802c9385).

| Operation | Source |
| --- | --- |
| Environment conversion and zero derivative | [environment.py, lines 470–495](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/src/qutip/core/environment.py#L470-L495) |
| Opposite Fourier samples | [floquet.py, lines 320–362](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/src/qutip/solver/floquet.py#L320-L362) |
| Response multiplier, zero mask, thermal transpose | [floquet.py, lines 389–449](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/src/qutip/solver/floquet.py#L389-L449) |
| Sparse generator and row sums | [floquet.py, lines 469–485](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/src/qutip/solver/floquet.py#L469-L485) |
| Temperature fallback | [floquet.py, lines 755–775](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/src/qutip/solver/floquet.py#L755-L775) |
| Equations to compare with the executable convention | [Floquet guide](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/doc/guide/dynamics/dynamics-floquet.rst#L255-L284) |
| Existing tensor regression | [test_floquet.py](https://github.com/qutip/qutip/blob/ba689c659183fff19889fd53017e9b69802c9385/tests/solver/test_floquet.py#L355) |

[Recorded identifiers](../tests/reference.json) distinguish the pinned solver blob `52f9252d40793f48781c27a158427258ab86fa65`, the wheel solver `d3eb0bad50d42adc59f2d133d2a280dc28af0b85` and the common environment `81405c62faed9a2882df06c73cde027d99cdc852`. The source file is loaded without editing it. The wheel's older sparse index behavior is separate from the physics. We claim no discovery of the integer pointer fix.

## Search boundary

The search covered public GitHub issues and PRs, the project's source, tests and guides, full-text web and scholarly search, and arXiv. Query families included `fmmesolve w_th spectral density power normalization finite temperature`, `Floquet zero frequency secular diagonal dephasing`, `pure dephasing independent projection rates qutrit`, `Markovian dephasing squared distances`, `star tree additive error squared distance`, `Chebyshev approximation dissimilarity pair sums` and `L infinity star metric approximation`. Searches also included broader formulations in approximation theory and multilevel relaxation. Query results and indexing will change over time.

We found no exact antecedent for the combination of four explicit lower bounds and an achieving allocation in Theorem 4. This limited negative search does not establish priority. Equivalent results may be stated in another language, in unindexed literature or under different optimization terminology. The basic rate identities and standard dephasing formulas are background. The conclusions concern one real diagonal jump with the paper's spectral restrictions.

[Formal boundary and reproduction instructions](../README.md) · [Paper](../paper/main.pdf)
