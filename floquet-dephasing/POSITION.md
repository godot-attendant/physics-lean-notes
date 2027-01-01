# A constrained approximation of correlated dephasing

[Paper](paper/main.pdf) · [Sharp result](Thermal/Conclusion.lean) · [Sources](evidence/README.md) · [Optimizer](tests/optimizers.py)

Reviewed on 1 January 2027. The solver convention and the approximation theorem have different evidential status.

## Existing knowledge

The [QuTiP discussion](https://github.com/qutip/qutip/issues/2828) and [documentation proposal](https://github.com/qutip/qutip/pull/2853) address the normalization question. [Schirmer and Solomon](https://arxiv.org/abs/quant-ph/0312231) study constraints on multilevel relaxation rates. [Fagnola and collaborators](https://arxiv.org/abs/1811.11784) relate Markovian dephasing to distances between noise coefficients. The shared diagonal jump, the need to treat zero frequency carefully and the invariance under real shifts of a Hermitian jump are background.

[Uniform approximation by sums](https://msp.org/pjm/1951/1-2/pjm-v1-n2-p04-p.pdf) is classical. [Eppstein and Wortman](https://arxiv.org/abs/0905.0283) study star embeddings with multiplicative distortion of a metric. Here squared differences can violate the triangle inequality. The cost is the largest **additive** discrepancy on distinct labels, zero-length branches are allowed and all branch lengths must be nonnegative.

## Result retained after comparison

For a single real diagonal jump and at least three labelled levels, the minimax error over independent projector rates is determined by the two smallest and two largest coefficients, with multiplicities. The [formula](README.md#best-independent-projector-approximation) comes with matching lower bounds and [an attaining construction](Thermal/Allocation.lean). The scalar callback imposes a further restriction. Searches for additive star fits, pair-sum approximation, dephasing constraints and public Lean implementations did not locate this specialized four-extreme formula. A result for nonmetric dissimilarities under the same nonnegativity constraint would be particularly relevant.

The [5,600 LP comparisons](tests/check_bounds.py) check the reduction independently. The objective controls individual coherence coefficients of a generator. Arbitrary complex jumps, general frequency degeneracies and channel distance at a later time are outside it. The QuTiP tests use the pinned solver in the environment described in the [reproduction notes](README.md#reproduce-the-numerical-evidence).
