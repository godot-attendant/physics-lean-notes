# Search record and claim boundaries

Screened on 31 December 2026 UTC, with a follow-up after deriving the thresholds. This is a topical audit of indexed publications, preprints, repository discussions and source snapshots. It does not establish worldwide priority or the absence of unpublished work.

## Why this project came first

[LAMMPS #5016](https://github.com/lammps/lammps/issues/5016) was open at inspection. It had eight replies from four accounts, including the maintainer, detailed implementation proposals and a December follow-up. Its original request concerns refactoring Monte Carlo energy evaluations. The narrower scientific motivation came from the [November proposal on candidates sharing a starting configuration](https://github.com/lammps/lammps/issues/5016#issuecomment-7191357795). It includes working implementation comparisons.

The [maintainer's note on EAM](https://github.com/lammps/lammps/issues/5016#issuecomment-7192457576), the [response on the density of surrounding atoms](https://github.com/lammps/lammps/issues/5016#issuecomment-7196944577) and the [December proof of concept](https://github.com/lammps/lammps/issues/5016#issuecomment-7874818252) already explain important pieces of the implementation problem. The [conflict-radius branch](https://github.com/Zheng-QianChen/lammps/blob/0c1eb892a880786f5c21b4534fa440cd16045995/doc/src/fix_atom_swap.rst#L278-L303) targets non-overlap. The [separate companion-instance prototype](https://github.com/Zheng-QianChen/lammps/blob/46cc9c9e637a39612577afe4bf33197933f283a2/src/MC/README_LOCAL_EVAL_POC.md) uses sequential changes within a swap. This package does not claim their ideas or diagnose a failure of those approaches.

The problem selected for independent analysis was the exact stationary coupling of two **overlapping** trials under unchanged isolated acceptance marginals. A scalar local energy evaluation and the decision to commit an overlapping pair are different operations.

## Search routes

Web and academic searches combined the terms below with searches of LAMMPS issues, pull requests, prototype branches, related simulation literature and Lean repositories. The post-derivation pass added the signs, interaction odds, shortest paths and minimax query question.

| Route | Representative phrases | Narrow comparison |
| --- | --- | --- |
| Atomistic MC | parallel alloy swap Monte Carlo, EAM shared neighboring density, conflict radius, local swap energy, simultaneous moves | Spatial separation, energy telescoping and many-body interaction are established. |
| Stationarity | synchronous Metropolis, probabilistic cellular automata, interacting flips, stale Gibbs, parallel update detailed balance, kinetic Ising | Distinguish a different invariant law or an exact sequential simulation from identical prescribed marginal rates. |
| Dependence | joint acceptance, maximal coupling, prescribed marginals, simultaneous moves, nonreversible global balance, probability allocation | Compare within-update two-bit couplings with couplings between two replicas. |
| Query model | bounded energy increments, exact predecision, delayed acceptance, lazy evaluation, minibatch MH, worst query lower bound | A single missing four-corner weight with known odds band is the charged observation. |
| Mathematical structure | Markov kernel interval constraints, shortest paths, Lipschitz extension, no-go theorem parallel update, heating at equilibrium | The general tools are classical. The array, rate bounds and explicit cap function require the specific marginal contract. |
| Formalization | Lean 4 Metropolis Hastings detailed balance, GitHub Gibbs concurrent flips, mathlib Markov kernels | General formal work on Markov chains is distinct from the exact statements in the linked modules. |

## Closest sources read or screened

- [Sadigh et al., scalable parallel alloy Monte Carlo](https://arxiv.org/abs/1012.5082), particularly pp. 5–7 of [the preprint](https://arxiv.org/pdf/1012.5082). Their domains make local energy changes additive, and their variance-constrained scheme has an additional global stage. [Anderson et al.](https://arxiv.org/abs/1211.1646) give a checkerboard GPU implementation with balance analysis.
- [Durand and White](https://www.cs.cmu.edu/~durand/papers/durandWhitePC00.pdf) analyze errors from simultaneous perturbations in parallel simulated annealing. [De Sa et al.](https://arxiv.org/abs/1602.07415) and [Terenin et al.](https://arxiv.org/abs/1509.08999) treat asynchronous Gibbs methods. [Cirillo et al.](https://arxiv.org/abs/2202.13223) compare synchronous and asynchronous metastability.
- [Low-temperature PCA](https://arxiv.org/abs/1606.03638), [diluted parallel Ising dynamics](https://arxiv.org/abs/2508.13168) and [adjusted discrete Langevin scores](https://arxiv.org/abs/2602.15587) were checked for variations on simultaneous updates. The target and the law of an individual move matter.
- [Feng, Sun and Yin](https://arxiv.org/abs/1702.00142), [Fischer and Ghaffari](https://arxiv.org/abs/1802.06676) and [Liu and Yin](https://arxiv.org/abs/2111.04044) cover distributed sampling and parallel simulation of single-site dynamics. [Angelino et al.](https://read.seas.harvard.edu/~kohler/pubs/angelino14accelerating.pdf) use parallel prefetching.
- [Suwa and Todo](https://arxiv.org/abs/1106.3562) allocate probability flow with global balance. [O’Leary, Wang and Jacob](https://arxiv.org/abs/2010.08573) obtain maximal couplings of MH kernels across replicas. Neither problem should be confused with setting the four double-event probabilities inside one update.
- [Müller and Janke](https://arxiv.org/abs/2508.09775) use energy bounds to avoid unnecessary work. [Banterle et al.](https://arxiv.org/abs/1503.00996) discuss delayed acceptance. [Zhang, Cooper and De Sa](https://proceedings.neurips.cc/paper_files/paper/2020/hash/e2a7555f7cabd6e31aef45cb8cda4999-Abstract.html) prove exact minibatch access tradeoffs. [Caracciolo, Pelissetto and Sokal](https://arxiv.org/abs/hep-lat/9307021) study an autocorrelation limitation.
- [Classical Lipschitz extension](https://ncatlab.org/nlab/files/Barr-WhitneyExtension.pdf#page=34) and [shortest-path difference constraints](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/16-minimum-cut.html) motivate the envelope proof. Fréchet bounds and the common subdistribution construction are standard.
- The [EAM manual](https://docs.lammps.org/pair_eam.html), [atom/swap](https://docs.lammps.org/fix_atom_swap.html) and [SGCMC](https://docs.lammps.org/fix_sgcmc.html) manuals were compared with [the upstream snapshot](https://github.com/lammps/lammps/tree/5cf3a5fda1a389d8aa91bad5f6abd753a84c89e1), especially [density and embedding](https://github.com/lammps/lammps/blob/5cf3a5fda1a389d8aa91bad5f6abd753a84c89e1/src/MANYBODY/pair_eam.cpp#L184-L224). The physical references include [Daw and Baskes](https://doi.org/10.1103/PhysRevB.29.6443) and [Cai and Ye](https://doi.org/10.1103/PhysRevB.54.8398). The actual frozen-energy test uses a separately identified binary distribution.

## What appears to remain distinct

I did not locate a direct match for the two-odds obstruction with arbitrary orientation-dependent functions and only stationarity, the simultaneous sharp uniform rate comparison, or the optimal reversible frontier query rule in (18)–(19). I also did not locate the precise pair-moment heating result coupled with these acceptance constraints. These are candidates for external scrutiny. The general warning about parallel bias, EAM overlap, conditional sampling and the elementary mass identities are established background.

The audit is limited by indexing, access to full text and terminology. Some searches returned abstracts or repository descriptions only. A contribution should be described by the exact hypotheses and theorems, without claims about being first, resolving the upstream issue, or improving real production efficiency.
