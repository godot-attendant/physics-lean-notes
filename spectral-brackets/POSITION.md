# A finite-mesh test after the wide root search

[Paper](paper/main.pdf) · [Probability bound](Lehmann/Probability.lean) · [Source notes](evidence/README.md) · [Paired Fortran checks](tests/cp/README.md)

Reviewed on 1 January 2027. Three questions need separate treatment.

## What already exists

The participants in [CP2K issue 6697](https://github.com/cp2k/cp2k/issues/6697#issuecomment-7313037402) diagnosed a fitting-range problem and tested the wider flag. [PR 6734](https://github.com/cp2k/cp2k/pull/6734) implemented changes. Multiple quasiparticle solutions, multipole difficulties in [GW100](https://doi.org/10.1103/PhysRevB.110.125146), [Nevanlinna continuation](https://arxiv.org/abs/2010.04572) and [residue identities](https://arxiv.org/abs/1908.03795) are established. A [Lean formalization of quasiparticle residues](https://github.com/hyllios/lean_dft/blob/3f73d0f519f8f9c7d8dd90abe6ad8eeb09a1e6e9/QM/Green/Quasiparticle.lean) already treats finite Lehmann poles and Dyson identities.

In [projection, pole estimation and semidefinite relaxation](https://doi.org/10.1103/PhysRevB.107.075151), the grid helps reconstruct a causal spectrum. The finite-grid bound here starts from given spectral data and probes a later step, localization of a Dyson solution by a translated sign scan. It provides no bound on reconstruction error.

## What the mathematical question adds

For a positive, finite, normalized scalar spectrum with adjacent gap information, how often does a translated grid bracket a particular solution in a cell free of an intervening singularity? The sharp worst-case probability, [optimal spacing of several shifts](Lehmann/Stagger.lean) and [inverse range of weights](Lehmann/Observe.lean) are the candidate contribution. Searches included rational secular equations, resolvents, moment bounds, divided differences and grid searches in electronic structure. We did not find these finite-resolution guarantees. The positivity and gap hypotheses matter.

## An implementation-level test

A separate boundary issue remains in the [inspected selector](https://github.com/cp2k/cp2k/blob/e6a351495c8c6ecba350bcab9ac899ece0ab4396/src/rpa_gw.F#L4919-L4934). The midpoint of a wide cell can lie inside the fine range while the desired root lies outside that range in the same cell. The [four scalar examples](results/examples.csv) include both this case and a root beyond the far boundary. The [2,400 deliberately selected cases](results/window.json) illustrate the consequences for a flag. The paired test recompiles isolated routines from the pinned snapshot. A [second run and exact control](SEAM.md) confirmed the result at the linked revision.

These runs give no estimate of a failure rate on molecules, and a synthetic positive spectrum cannot guarantee a lossless numerical fit. The clipping comparison is experimental and the selected energy stays unchanged in these tests.
