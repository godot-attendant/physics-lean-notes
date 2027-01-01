# Selection and prior-art record

Checked 31 December 2026 UTC. This record supports a scoped working paper and the choice of a well-attended existing thread. It cannot certify first discovery.

## Discussion before formulation

[CP2K issue 6697](https://github.com/cp2k/cp2k/issues/6697) was open at review. Five distinct accounts including the author contributed, with eight comments after the opening post between 27 November and 1 December. The substantive exchanges include a reported instability, independent molecule tests, a question on floors and stretched domains, new GW100 results, and discussion of when a wider scan is worth its cost. The [last reported experiment](https://github.com/cp2k/cp2k/issues/6697#issuecomment-7313037402) describes the range and criterion. We do not attribute the original spectral diagnosis, the larger range or the wider flag to this study.

* [PR 6495](https://github.com/cp2k/cp2k/pull/6495) introduced the continuation and diagnostics.
* [PR 6594](https://github.com/cp2k/cp2k/pull/6594) pursued faster continuation.
* [PR 6734](https://github.com/cp2k/cp2k/pull/6734) already merged the two changes discussed in the issue on 3 December. [PR 6771](https://github.com/cp2k/cp2k/pull/6771) concerns a reference change.
* [PR 6964](https://github.com/cp2k/cp2k/pull/6964) addressed too few fit windows, [PR 7049](https://github.com/cp2k/cp2k/pull/7049) concerns band-edge warnings and [PR 7552](https://github.com/cp2k/cp2k/pull/7552) concerns parallel work distribution.
* The [manual](https://manual.cp2k.org/trunk/methods/electronic_structure/band/gw.html) explains the marks. The experiment uses the pinned [selector](https://github.com/cp2k/cp2k/blob/bdec97139b70671225d02575614feeaa9cce1e11/src/rpa_gw.F#L4726), [frequency windows](https://github.com/cp2k/cp2k/blob/bdec97139b70671225d02575614feeaa9cce1e11/src/bandstructure/gw_utils_nevanlinna.F#L52) and [voting code](https://github.com/cp2k/cp2k/blob/bdec97139b70671225d02575614feeaa9cce1e11/src/bandstructure/gw_utils.F#L4825) as the detailed reference.

## Nearest results and distinctions

| Prior work | Reused insight | Question pursued here |
| --- | --- | --- |
| [Loos, Romaniello and Berger, spherium](https://arxiv.org/abs/1803.04234) and [Di Sabatino, Loos and Romaniello, Hubbard dimer](https://arxiv.org/abs/2108.00311) | Several GW solutions can compete and exchange weight. | How large can a mesh be before it fails to isolate a specified weight? |
| [FHI-aims tutorial](https://fhi-aims-club.gitlab.io/tutorials/rpa-and-gw-for-molecules-and-solids/Part-1/MultipleGWSolutions/) and [Marie and Loos](https://arxiv.org/abs/2303.05984) | Multiple solutions and regularization have an established literature. | How should a search diagnose a solved scalar equation without changing that equation? |
| [Fei, Yeh and Gull](https://arxiv.org/abs/2010.04572) | Causal continuation and the Schur construction. | What can fail downstream even for causal input? |
| [Denton, Parke, Tao and Zhang](https://arxiv.org/abs/1908.03795) | Spectral residues, eigenvectors and interlacing of principal minors. | Which phase lengths are attainable at fixed adjacent gaps and peak weight? |
| [Postek, Ben-Tal, den Hertog and Melenberg](https://optimization-online.org/wp-content/uploads/2015/06/4946.pdf), Remark 1 and references | The classical Edmundson–Madansky endpoint inequality and Jensen bound. | In reciprocal energy coordinates, one endpoint distribution minimizes the regularized propagator across the gap. This leads to the two-sided phase and stencil results. |

We found no direct match for the sharp phase law with both gap bounds, the full finite-stencil inverse interval, or this precise clipped-window regression. The spectral model and the extremal-measure tools are established. The product of protected distances is consistent with classical interlacing. We do not claim a new general interlacing theorem.

## Search trail

The review combined public issue and PR histories, GitHub source at a pinned revision, general web searches, documentation, and full-text scholarly search of arXiv material. Representative search strings and variants included

- `GW quasiparticle multiple solutions highest spectral weight guaranteed bound missing root search`
- `Green function analytic continuation Christoffel quasiparticle weight upper bound moment problem residue`
- `select_qp_maxz`, `larger_z_in_wide_window`, `wide_step`, `CP2K Nevanlinna wider root check`
- `GW pole zero separation lower bound eigenvector principal submatrix interlacing spectral gap`
- `quasiparticle weight central difference self-energy derivative error bound gap`
- `Stieltjes transform sharp endpoint lower bound reciprocal moments random mesh phase`
- `quasiparticle pole random shift bracketing probability sharp residue bound`
- `finite energy estimates inverse central slope upper bound satellite spectral weight`
- `GW 准粒子方程 多解 能量网格 极点 最大谱权重 漏解 重整化因子`
- `Lean formal proof quasiparticle sign bracketing spectral weight principal minor`

Related articles use different conventions for the sign, root equation, regularization and definition of weight. A search can miss work described in other languages or in private code, non-indexed notes, articles behind access controls, theses and unreleased branches. The proposed implementation change is a local experiment. Upstream review and testing on real inputs remain necessary.
