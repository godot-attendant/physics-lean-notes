# From mixed samples to a bound on the whole cell

[Paper](paper/main.pdf) · [Extremal results](CellGrid/Sharp.lean) · [Test program](tests/vertex.py) · [References](README.md#related-work)

Reviewed on 1 January 2027. The question is the sharp gap between a sampled range and the full range of a low-degree tensor polynomial.

## What the literature already covers

Pointwise violations between selected nodes are a known limitation of sampled bounds. See [Džanić on continuous bounds](https://arxiv.org/abs/2401.03089), [related limiting strategies](https://arxiv.org/abs/2404.12965) and [bounds for high-order elements](https://arxiv.org/abs/2504.11688). [Polynomial meshes](https://arxiv.org/abs/2311.18656) give the mathematical setting. A [public Lean development on TVD limiting](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2207.02954/Papers/arxiv_2207_02954/TVDLimiter.lean) studies a different limiting question.

The search looked specifically for sharp sup norms on a **union** of tensor grids with exactly one Lobatto axis, including translated searches for polynomial norming sets and bound-preserving quadrature. No matching table of exact attained constants was found. The numerical values depend on that choice of axes, the degree per coordinate, and the dimension.

## A test with a margin at every sample

The [ASPECT loop](https://github.com/geodynamics/aspect/blob/e06719a2808c149593cfbe05b0d5e9fc60381faf/source/simulator/helper_functions.cc#L1391-L1486) builds the mixed grids. The [range check](https://github.com/geodynamics/aspect/blob/e06719a2808c149593cfbe05b0d5e9fc60381faf/source/simulator/helper_functions.cc#L1555-L1560) reads only the values there. In reference coordinates ξ, η in [0,1] set

$$
u(\xi,\eta)=0.5+0.8(2\xi-1)(2\eta-1).
$$

At a degree-one sample exactly one of the centered factors has magnitude one and the other has magnitude $1/\sqrt{3}$. The eight samples lie between 0.03811978 and 0.96188022. Two vertices give −0.3 and 1.3. The strict sample margins keep this test away from floating-point ties.

After downloading the pinned file as described in the [README](README.md#reproduce), run `python -B tests/vertex.py build/helper_functions.cc`. The test compiles the original grid construction and trouble-cell comparison in an isolated harness. It checks the sample count, both extrema, the flag and both corner values. The flag is false.

A vertex check controls a multilinear field because its values are convex combinations of vertex values. [Quadratic fields](CellGrid/Guards.lean) require more care. The test does not diagnose the original runs in [issue 7287](https://github.com/geodynamics/aspect/issues/7287), and no full simulation was performed.
