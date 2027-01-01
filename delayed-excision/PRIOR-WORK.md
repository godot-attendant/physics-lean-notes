# Prior work and scope of the search

The project was chosen from an existing [SpECTRE discussion](https://github.com/sxs-collaboration/spectre/issues/6928) before deriving the model. The issue contained 11 comments by five distinct accounts, with follow-up through 24 September 2026. The first report was posted on 28 October 2025. The discussion and these notes were checked on 31 December 2026 UTC.

## Closest upstream work

| Record | What is already there |
| --- | --- |
| [Original report and diagnostic](https://github.com/sxs-collaboration/spectre/issues/6928) | A distorted frame coverage problem and explicit concern about control timescales. |
| [Existing decrease factor](https://github.com/sxs-collaboration/spectre/issues/6928#issuecomment-3459293210) | The built-in factor was identified by the maintainers. |
| [Discussion of a softer rule](https://github.com/sxs-collaboration/spectre/issues/6928#issuecomment-3842858359) and [predictor experiment](https://github.com/nilsvu/spectre/commit/b90f6f69ecfe39cf50e2ec9e3fdd34b74bf9b465) | The cost of horizon finding and the effect of earlier intervention were already under discussion. |
| [Draft PR 7100](https://github.com/sxs-collaboration/spectre/pull/7100) and [feedback](https://github.com/sxs-collaboration/spectre/issues/6928#issuecomment-4164258788) | An approximate upper setting for relative separation and initial feedback. Still a draft in the snapshot. This proposal belongs to the upstream contributors. |
| [PR 5142](https://github.com/sxs-collaboration/spectre/pull/5142), [PR 7396](https://github.com/sxs-collaboration/spectre/pull/7396), [PR 7611](https://github.com/sxs-collaboration/spectre/pull/7611) | Changes to the crossing predictor and horizon smoothing pipeline. The final two changes postdate the initial issue. |

## Literature checks

The search covered the repository history, project documentation, general scholarly web results and arXiv full text. These are the main combinations and nearby results. These phrases describe search families, not a count of distinct papers.

* **Excision and measurement frequency.** Dynamical excision, apparent horizon tracking, comoving characteristic speed, timescale tolerance, size control, dual frame and relative distance. [Hemberger et al.](https://arxiv.org/abs/1211.6079), section 5, supply the control framework. [Scheel et al.](https://arxiv.org/abs/1412.1803), equations 14–19, describe related tolerance and crossing choices. [Lovelace et al.](https://arxiv.org/abs/2410.00265) describe SpECTRE binary evolutions. [Bhattacharyya et al.](https://arxiv.org/abs/2101.12094) address spherical excision with a dual foliation approach. Positive outflow and radius locking have extensive precedents.
* **Geometric bounds.** Accreting black holes, Vaidya growth, mass slope, horizon proximity, closest approach, spacelike slicing, trapped surface. [Booth and Martin](https://arxiv.org/abs/1007.1642) treat the distance between horizons. [Schnetter and Krishnan](https://arxiv.org/abs/gr-qc/0511017) show why symmetry matters. [Tippett and Booth](https://arxiv.org/abs/1406.4039) investigate collapsing dust, geometric boundaries and timelike approach. This study fixes a spherical gauge and an artificial cut.
* **Control and games.** Self-triggered pursuit, moving intervals, robust tracking, relative error, monotone Lipschitz target, finite observations, sensor delay, dwell time, barrier methods, geometric and optimal schedules. [Aleem et al.](https://arxiv.org/abs/1512.06184) consider autonomous measurement timing for capture. [Maity](https://arxiv.org/abs/2303.15598) studies finite sensing under pursuit and fuel or time constraints. [Antunes and Hespanha](https://arxiv.org/abs/2310.17031) optimize periodic sampling for discrete-time linear feedback under norm objectives.
* **Small instantaneous errors.** Size control damping threshold, control_error_delta_r, drift, deadband, minimum hitting time and relative-error envelopes. [SpECTRE size documentation](https://spectre-code.org/namespacecontrol__system_1_1size.html) and the two pinned implementations are the direct references. The scalar derivative comparison used here is elementary.

The exact combination searched for was the finite-hold relative interval with delayed observations, a two-sided speed bound and a minimum spacing that exempts the last hold. A second search targeted the time to reach a prescribed ratio under the actual radial error formula. I found no matching formula in the reviewed sources. A more general theorem in another vocabulary or an unpublished result can still cover either problem. These are independent derivations in an idealized model and do not settle the upstream issue.
