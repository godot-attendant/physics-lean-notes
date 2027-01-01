# What can a density measurement rule out?

[Paper](paper/main.pdf) · [Exact bounds](Halo/Range.lean) · [Earlier search](SEARCH.md) · [Fixed-aperture experiment](APERTURE.md)

Reviewed on 1 January 2027. This comparison separates an inverse problem about unresolved profiles from a numerical integration question.

## Existing results

[Hall and Gondolo](https://arxiv.org/abs/astro-ph/0602400) relate enclosed mass and annihilation for specified inner profiles. [Navarro and collaborators](https://arxiv.org/abs/astro-ph/0311231) use local and mean density to constrain a cusp under a slope assumption. [Evans, Sanders and Geringer-Sameth](https://arxiv.org/abs/1604.05599) analyze angular J and D factors. [Delos and White](https://arxiv.org/abs/2209.11237) and [Vasiliev](https://arxiv.org/abs/0707.3334) give important physical context for the possible density shapes. Reverse integral inequalities for [monotone functions](https://files.ele-math.com/articles/mia-04-16.pdf) provide related mathematical tools.

## Claim retained after comparison

For a continuous profile with normalized boundary value, a cap and the two order conditions on `f` and `x² f`, the paper determines **all attainable volume second moments** at fixed first moment. It supplies optimizing shapes, stability statements, an extension to finite radial data and a [sharp endpoint sampling test](Halo/Grid.lean). The minimum and maximum concern the same data. An earlier sharp weighted inequality characterizing both envelopes for this cone would be directly relevant even outside astrophysics.

The second search included work on quasi-concave functions, inverse inequalities, center cutoffs, profile-independent constraints, quadrature and J-factor codes. No equivalent two-sided classification was located. The class does not impose phase-space consistency or dynamical equilibrium. The [finite-distance distinction](Halo/Bias.lean) matters when comparing the mass constraint with an observed decay signal.

## What the code can test

The [pixel integration proposal](https://github.com/gammapy/gammapy/issues/7091#issuecomment-7658678454) and the initial numerical diagnosis belong to the participants in that thread. The additional [three-resolution comparison](APERTURE.md) holds the aperture fixed and logs the smallest query radius. It checks the integrated signal before any map resampling. The theorem on radial shells does not prescribe an angular pixel size.
