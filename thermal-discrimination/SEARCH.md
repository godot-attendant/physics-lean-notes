# Discussion and related-work record

Reviewed 31 December 2026 UTC through 1 January 2027 China Standard Time. Discovery used public GitHub issues, pull requests and source history, ordinary web searches, scientific full-text retrieval and arXiv search. The links below point to the original publications or project discussions. This is a prior-work screen, not proof of priority.

## The existing discussion came first

[quantumlib/Cirq #2183](https://github.com/quantumlib/Cirq/issues/2183) was open with nine comments from five people. The thread concerns channel distances. It includes a [performance concern](https://github.com/quantumlib/Cirq/issues/2183#issuecomment-535231817), an [amplitude damping example and request for a diamond norm](https://github.com/quantumlib/Cirq/issues/2183#issuecomment-944618256), a [maintainer assigning the work](https://github.com/quantumlib/Cirq/issues/2183#issuecomment-4995964569) and a [candidate CVXPY implementation on 15 November 2026](https://github.com/quantumlib/Cirq/issues/2183#issuecomment-6886794054). It is low priority according to an early comment. The general implementation has an assignee. The possible contribution here is a solver-independent regression value, with a proof, within that existing thread.

Related PR searches for the diamond norm and channel distance returned, among other things, [#1842](https://github.com/quantumlib/Cirq/pull/1842), which concerns a unitary trace distance bound. No reviewed PR supplied the proposed regression and thermal phase diagram. This search cannot rule out unindexed work or local branches.

The inspected source revision is [c4962083ae3b](https://github.com/quantumlib/Cirq/tree/c4962083ae3bf0a360de4c30ccbbd12499da8d21). Compare [common_channels.py](https://github.com/quantumlib/Cirq/blob/c4962083ae3bf0a360de4c30ccbbd12499da8d21/cirq-core/cirq/ops/common_channels.py), [channels.py](https://github.com/quantumlib/Cirq/blob/c4962083ae3bf0a360de4c30ccbbd12499da8d21/cirq-core/cirq/qis/channels.py) and the [bound protocol](https://quantumai.google/reference/python/cirq/trace_distance_bound). The two functions involved in generating the GAD Choi matrices were compared at Python syntax-tree level to the installed Cirq 1.8.0 functions. The comparison returned equal for both.

## Search stages

Before selecting the physics target, I searched the broader problem and then its closest specializations. A separate search preceded the fixed-energy extension and another preceded the common-bath classification. Representative combinations used the following terms, with hyphenation, terminology and author variants.

| Search group | Terms used together |
| --- | --- |
| Distance formulas | generalized amplitude damping, diamond norm, thermal relaxation, arbitrary qubit channels, difference, closed form, phase-covariant, Choi |
| Priors | binary hypothesis testing, unequal priors, Bayesian channel discrimination, entanglement advantage, single-use, decision tree, minimax |
| Geometry | disconnected prior intervals, number of components, ancilla advantage, reentrant, phase diagram, optimal entanglement |
| Energy | fixed mean energy, signal energy, classically assisted, separable, preparation flags, convex hull, time sharing, energy-constrained diamond norm |
| Common bath | two relaxation rates, same temperature, thermalization, different couplings, damping strength, Lindblad dynamics, ancilla, threshold |
| Verification | Watrous SDP, process POVM, qubit tester, optimal Schmidt input, Cirq Kraus Choi, diamond distance |

## Closest works read or screened

| Source | Consequence for the claim |
| --- | --- |
| [Sacchi, Rexiti and Mancini, 2607.03757](https://arxiv.org/pdf/2607.03757) | The introduction sets equal priors. Lemma 1 and Eqs. 36–37 reduce the assisted problem to one Schmidt parameter. Proposition 1 gives sufficient fixed-time mechanisms. The final section lists unequal priors among further directions. This is the closest starting point. The timing optimization and the one-parameter reduction are prior work. |
| [Khabbazi Oskouei, Mancini and Rexiti, 2211.15108](https://arxiv.org/pdf/2211.15108) | Equal probability in the setup. Theorems III.5 and IV.1 analyze entanglement for extremal and nonextremal qubit channels. An equal-prior criterion alone would substantially overlap. |
| [On the discrimination of qubit channels, 2008](https://doi.org/10.1016/j.physleta.2007.10.054) | Weighted channel discrimination and bipartite probes predate this work. Only public abstract and indexed excerpts were available here, leaving a specific uncertainty about algebraic overlap. |
| [Pereira and Pirandola, 2009.04783](https://arxiv.org/pdf/2009.04783) | Section II D gives ordinary damping diamond norms in Eqs. 39–40. Used directly as a regression on 10,201 channel pairs. |
| [Rexiti and Mancini, 2009.01000](https://arxiv.org/pdf/2009.01000) | Ancilla-assisted and unassisted amplitude damping discrimination is established. Neither the nonoptimality of a basis probe nor the occurrence of assistance is a new claim. |
| [Sacchi, quant-ph/0506072](https://arxiv.org/abs/quant-ph/0506072) and [quant-ph/0507081](https://arxiv.org/abs/quant-ph/0507081) | Weighted Pauli tests and minimax comparisons already allow prior-dependent changes of optimal strategy. |
| [Sacchi, 2504.00747](https://arxiv.org/abs/2504.00747) | Interrogation time and entanglement in Pauli dynamics. This paper keeps the channel pair fixed across the prior scan. |
| [Manna, 2602.05521](https://arxiv.org/abs/2602.05521) and [Lien and Quintino, 2605.31519](https://arxiv.org/abs/2605.31519) | Noisy single-shot comparisons and cases where maximally entangled inputs are suboptimal. One nonmaximal optimum is useful as a fixture, not an originality argument. |
| [Watrous, 1207.5726](https://arxiv.org/abs/1207.5726), [0901.4709](https://arxiv.org/abs/0901.4709) and [Jenčová and Plávala, 1603.01437](https://arxiv.org/pdf/1603.01437) | Completely bounded norms, tester programs and the link between a tester and a probe. The latter paper gives the process POVM construction around Eqs. 3–4. |
| [Khatri, Sharma and Wilde, 1903.07747](https://arxiv.org/abs/1903.07747) and [Siudzińska, 2210.17448](https://arxiv.org/abs/2210.17448) | Physical channel family and geometry. Retain the relative complex coherence when forming a weighted difference. |
| [Shirokov, 1706.00361](https://arxiv.org/abs/1706.00361) and [Gagatsos, 2610.30295](https://arxiv.org/abs/2610.30295) | Energy-constrained norm theory and bosonic pure-probe results. Distinguish a signal-only mean equality, a reported classical mixture, an energy ceiling and a total photon budget. |
| [Salzmann et al., 2610.03629](https://arxiv.org/abs/2610.03629) | Generalized thermal damping appears in controlled Lindbladian discrimination with a Stein exponent. A single use and a Bayes risk have a different objective. |
| [Classical assistance for bosonic dephasing, 2610.13854](https://arxiv.org/abs/2610.13854) | Assisted capacities under an average photon constraint. This concerns communication rates rather than a finite recorded preparation in a binary experiment. |

## Decision

No matching theorem was located for all of the following.

1. A sharp universal three-component bound with a positive-gap thermal example stable under a coefficient ball.
2. The exact interior fixed-mean predicate against any finite classical preparation tree, with a quantitative gap.
3. The shared-bath two-to-three transition and exact difference between the winning sets for the two resource models.

The mathematically useful question survived this screen. Equivalence to a result under different coordinates, an unindexed manuscript, or a restricted-access paper remains possible. See the [subsequent comparison](POSITION.md). The discussion requests channel-distance software and does not itself pose the entire mathematical question.
