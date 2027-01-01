# Scope and priority check

Public evidence was checked on 31 December 2026 UTC, 1 January 2027 in China. This is a search record and source map. Search coverage cannot establish worldwide priority.

## Starting point

[SmileiPIC/Smilei #642](https://github.com/SmileiPIC/Smilei/issues/642) was open with 20 comments and six participant accounts at screening. The [maintainer's follow-up](https://github.com/SmileiPIC/Smilei/issues/642#issuecomment-6580578135) and [reported higher-mode residuals](https://github.com/SmileiPIC/Smilei/issues/642#issuecomment-6621878990) motivate the question of which charge can balance the azimuthal current. The reported plasma example is independent of the test in this directory. Its authors already noticed the midpoint phase. The zero-mode issue and its [upstream change](https://github.com/SmileiPIC/Smilei/commit/5909bcbca43a253077680ed3a21d4772cec0b7e9) are outside this study.

An [earlier report linked in the discussion](https://github.com/SmileiPIC/Smilei/issues/642#issuecomment-1674448083) could not be read from its [Overleaf link](https://www.overleaf.com/read/hptynqbzzrpj). Its contents could overlap. No claim of exclusive discovery is made.

## Exact executable scope

The public base commit [49367cf](https://github.com/SmileiPIC/Smilei/tree/49367cfe90e3f42d2d59dd9d5204009856b56e5a) named in the experimental comment has precisely the same scalar projector, standard Ampère update and patch geometry sources as revision 563c229a3101. The private zero-mode edit and the plasma namelist were unavailable.

The patch geometry blob checked against the later revision is `24e83fad9c010c7036e82cf6d62a50131d469561`.

| Source | What was checked |
|---|---|
| [Earlier scalar projector](https://github.com/SmileiPIC/Smilei/blob/563c229a310174eadfa47fe102d9a6fe85756e37/src/Projector/ProjectorAM2Order.cpp) | Git blob `9ed6c0f60f1172a6841e5a7707e855da10ef0a11` |
| [Later scalar projector](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/Projector/ProjectorAM2Order.cpp) | Git blob `cbd22e26b65128dad9156622a6712e958f857218` |
| [Ampère update](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/ElectroMagnSolver/MA_SolverAM_norm.cpp#L17-L104) | Both revisions use `1e78a85ce87765798efeb648c3e9e79469f7955b` |
| [Patch metrics](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/Patch/PatchAM.cpp#L103-L124) | Absolute distances at the signed and dual indices in the nonspectral branch. These are reproduced in the shim. |
| [Shape and phase](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/Projector/ProjectorAM2Order.cpp#L95-L148) | Endpoint unit factors, five samples, mean radius and half step |
| [Sweeps and angular multiplier](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/Projector/ProjectorAM2Order.cpp#L162-L255) | Inner and outer recurrences, midpoint density, nonzero-mode initialization and current |
| [Axis routine](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/Projector/ProjectorAM2Order.cpp#L378-L439) | The coefficient is minus one for every positive mode, including even modes. Opposite radial face order matters. |

The tests supply the same inverse geometry arrays used on one on-axis patch with an oversize of two. Metric initialization, particle data, field storage and the linkage of methods are input assumptions. The arrays are compared against independent analytic samples. The proof package checks the resulting algebra over exact real and complex numbers. It does not certify compiler behavior or that a particular external simulation ran this branch.

## Nearest prior work

| Public reference | What it already supplies | Distinction relevant here |
|---|---|---|
| [Esirkepov (2001)](https://doi.org/10.1016/S0010-4655(00)00228-9) | Shape differences and charge-conserving currents | The standard product split is background. |
| [Davidson et al., equations 26–31](https://arxiv.org/pdf/1403.6890#page=9) | Derivation of modal angular currents from continuity | We use that principle to diagnose the specified scalar implementation. |
| [Smilei paper](https://arxiv.org/abs/1702.05128) and [algorithm notes](https://smileipic.github.io/Smilei/Understand/algorithms.html) | Physical and software context | The tests refer to precise code revisions. |
| [Lehe et al.](https://arxiv.org/abs/1507.04790) | Spectral quasi-cylindrical treatment | The finite-difference field stencil is essential here. |
| [Majorosi et al.](https://arxiv.org/abs/2605.12132) | Higher-order solver and near-axis representation | This study does not propose a new field solver. |
| [Nonuniform meshes](https://arxiv.org/abs/2606.09168) and [An et al.](https://arxiv.org/abs/2609.03550) | Other cylindrical deposition and field formulations | Useful for checking metric factors and avoiding generality claims. |
| [Pukhov and Wilson, section 6.3](https://arxiv.org/pdf/2612.01243#page=14) | Grid radius, endpoint-phase arithmetic average, parity-aware folding at charge level | The midpoint used here is a geometric half phase. The two independent current circulations are specific to the pinned stencil. |

Searches included the project code and issue history, article titles and abstracts, full-text equation searches, and English, Chinese and French web queries. Search families included `ProjectorAM2Order Jt rho sign imode`, `quasi-cylindrical charge conservation radial folding axis negative radius`, `closed particle path current deposition single-valued density`, `Smilei angular midpoint residual nonzero modes`, `轴线 网格 方位角 电荷守恒 电流沉积`, and `Smilei conservation de charge dépôt de courant azimutal axe`. Accessible results did not resolve the pair of position-only compatibility tests for these versions.

## Reproduction boundary

The sharp minimax result is for one four-corner cycle, with four unconstrained complex charge values. The crossed-trial theorem needs unequal shape weights and a shared phase different from the arithmetic average of the two endpoint factors. The dedicated axis theorem verifies the imposed equations only. On-axis division, branch selection in floating point, continuum regularity, the vectorized and first-order projectors, and long-time plasma dynamics remain outside the guarantee.
