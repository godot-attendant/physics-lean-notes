# What a closed particle path can test

[Paper](paper/main.pdf) · [Lean entry](Modal.lean) · [Source comparison](evidence/README.md) · [Numerical checks](tests/result.json)

Reviewed on 1 January 2027. This is a test of two particular scalar second-order projector revisions in Smilei.

## Earlier work and remaining uncertainty

The positive-mode question, field-dump residuals and the diagnostic phase were already raised in [the original discussion](https://github.com/SmileiPIC/Smilei/issues/642#issuecomment-6621878990). The [zero-mode change](https://github.com/SmileiPIC/Smilei/commit/5909bcbca43a253077680ed3a21d4772cec0b7e9) concerns a different term. [Davidson et al.](https://arxiv.org/pdf/1403.6890#page=9) derive azimuthal currents from modal continuity. [Pukhov and Wilson](https://arxiv.org/pdf/2612.01243#page=14) already discuss the role of the grid radius, a phase average and parity-aware folding. A general recipe for charge conservation would duplicate important prior work. A [conservative 3D cylindrical deposition scheme](https://doi.org/10.1007/s40571-022-00513-6) also treats near-axis geometry, using a spatial grid in azimuth. Here the angular index is a Fourier mode and the quantities being tested come from the specific Smilei scalar implementation.

The [report linked in 2023](https://github.com/SmileiPIC/Smilei/issues/642#issuecomment-1674448083) could not be inspected. Its contents may overlap. Searches using the file name, commit history, angular current, reflection, radial support, cylindrical deposition and closed-orbit compatibility did not reveal the two explicit cycles below in an accessible source.

## What is independently checkable

A position-only density has zero total difference around any closed path. The paper supplies two finite cycles with nonzero accumulated current divergence, including a [constant-angle cycle](Modal/Meridian.lean) where phase interpolation cannot explain the discrepancy. A [minimax bound](Modal/Minimax.lean) quantifies the best residual achievable on each cycle. These are statements about the specified discrete operators, irrespective of any alternative convention for the plotted density.

A further source comparison checked the scalar projector at [the reported base](https://github.com/SmileiPIC/Smilei/blob/49367cfe90e3f42d2d59dd9d5204009856b56e5a/src/Projector/ProjectorAM2Order.cpp), [develop at the time of inspection](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/Projector/ProjectorAM2Order.cpp) and [the default branch snapshot](https://github.com/SmileiPIC/Smilei/blob/3b0b528ebbffbd6f554fa8a70762b63d7aecc84f/src/Projector/ProjectorAM2Order.cpp). The latter two have identical file content. The isolated tests cover 148 steps and 39,080 output rows. They do not reproduce the plasma run, establish long-time consequences, address the vectorized projector or identify the authors' intended charge convention.
