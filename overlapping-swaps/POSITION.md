# Two acceptance decisions on one interacting square

[Paper](paper/main.pdf) · [Theorem table](README.md#main-results) · [Earlier search](SEARCH.md)

Reviewed on 1 January 2027. The question is which couplings can preserve the two prescribed single-trial acceptance probabilities when the trials share an interaction.

## Nearby approaches

The [LAMMPS thread](https://github.com/lammps/lammps/issues/5016#issuecomment-7191357795) and the [associated implementation](https://github.com/Zheng-QianChen/lammps/blob/0c1eb892a880786f5c21b4534fa440cd16045995/doc/src/fix_atom_swap.rst#L278-L303) already distinguish concurrent energy evaluation from resolving conflicts. [Domain decomposition](https://arxiv.org/abs/1012.5082) separates interacting work spatially. A [recent GPU prefetch study](https://arxiv.org/abs/2612.36384) processes proposed moves in a prescribed sequence. [Local swap-energy calculations](https://doi.org/10.1016/j.cpc.2026.110574) address evaluation cost. The [coupled-chain literature](https://arxiv.org/abs/2010.08573) considers marginals of different replicas. These are important ways of approaching parallelism.

The distinction also applies to [checkerboard scheduling on GPUs](https://arxiv.org/abs/1211.1646) and [coloring a residual interaction graph](https://arxiv.org/abs/1503.03295). Both create groups of moves that can be processed in parallel. The difficult case here keeps the interaction between the two decisions and fixes their separate acceptance marginals.

## What is being compared

Here there is one initial configuration, one four-state orbit, two commuting proposals, and a common mixed-energy bound. The isolated lazy Metropolis marginals must hold in **every row**. Neither simultaneous acceptance nor conditional independence is imposed. With that constraint, [local information alone](Alloy/Impossibility.lean) and [knowledge of the joint state](Alloy/Rates.lean) lead to different feasible sets. Even with full information the stationary and reversible boundaries differ. On the reversible boundary [the minimax query rule](Alloy/Optimum.lean) gives a further cost statement.

A search covering probabilistic cellular automata, parallel Ising dynamics, interacting swaps, coupling bounds, energy prefetching and public code did not identify the same universal thresholds or the frontier query formula. This is a limited originality assessment. The heating result has a [higher-order caveat](Alloy/Parity.lean). It would be unsafe to extrapolate it to arbitrary simultaneous updates.

## Evidence boundary

The [energy calculations](README.md#reproduce-the-tests) use frozen configurations. Stationarity, reversibility, reversibility at minimum query cost and production throughput are distinct questions. No claim is made about mixing, speedup, a defect in LAMMPS, or an upstream submission.
