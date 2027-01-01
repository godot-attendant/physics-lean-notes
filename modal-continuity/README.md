# Two closed paths for a cylindrical particle projector

[Collection](../README.md) · [Scope and prior work](POSITION.md) · [Fixed-angle check](RECTANGLE.md)

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean entry point](Modal.lean) · [Numerical results](tests/result.json) · [Evidence and scope](evidence/README.md)

An independent investigation of the positive-mode question in [Smilei #642](https://github.com/SmileiPIC/Smilei/issues/642#issuecomment-6621878990). This study is a research draft prepared with AI assistance. The calculations can be checked without access to a simulation cluster. No upstream endorsement is implied.

## Result

The public base commit [49367cf](https://github.com/SmileiPIC/Smilei/tree/49367cfe90e3f42d2d59dd9d5204009856b56e5a) named in the experimental comment has precisely the same scalar projector, standard Ampère update and patch geometry sources as revision 563c229a3101. The private zero-mode edit and the plasma namelist were unavailable.

With the scalar second-order deposition at the two pinned revisions, **no single-valued function of particle position can balance the specified currents on every step**. A charge difference sums to zero on a closed path. The measured current divergence has a nonzero sum on each of two four-edge paths.

| Path | Ring | Motion | Sum of normalized defects | Optimal worst step on that path |
|---|---:|---|---:|---:|
| A | 4 | Two radii and two phases, mode one | $165i/51232$ | $165/204928$ |
| B | 1 | Two radii and two axial positions, fixed angle, any positive mode | $1/256$ | $1/1024$ |

For a single cycle the optimum is the absolute circulation divided by four. One can assign the four charges successively to give every edge that same complex residual. The optimum for multiple coupled cycles could be larger.

For endpoint charge, let $W^\pm$ be the two shape weights before reflection, $g$ the shared phase and $z_0,z_1$ the endpoint phases. Define $B(W)=W_1(z_1-g)-W_0(z_0-g)$. If the mean particle radius is $\bar r_p$ and the ring radius is $r_j>0$, the normalized defect is

$$
\mathcal R=(1-\bar r_p/r_j)\, B(W^+-W^-)+2 D F^- .
$$

Here $D F^-$ is the radial divergence at the negative storage index in ascending storage order. The second term is confined to the first positive ring. A change of radius alone cannot cancel it. The paper gives the unique azimuthal correction with the meridional currents fixed and the alternative oriented radial fold. These algebraic alternatives have not been assessed for stability or self-force.

## Reproduce the formal results

Install the toolchain named in [lean-toolchain](lean-toolchain) using elan. The [Lake manifest](lake-manifest.json) pins mathlib and all transitive packages.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py
```

The last command calls the Lean distribution's `replayFromImports` in a separate process for each module, using Python 3 as a driver. On the test host the single-process `leanchecker -v Modal` command ended with Windows exception code `0xC0000005`. The isolated run invokes the same replay function and requires every module to return successfully. This is a second kernel pass in the same implementation. See [axiom output](checks/axioms.txt) and [replay output](checks/replay.txt).

| Question | Formal source |
|---|---|
| Do both five-point sweeps work at every index and centre shift? | [Stencil](Modal/Stencil.lean), [Support](Modal/Support.lean) |
| Does the complex half step give the turn source? | [Phase](Modal/Phase.lean), [Assembly](Modal/Assembly.lean) |
| What is the defect before and after reflection? | [Base](Modal/Base.lean), [Local](Modal/Local.lean), [Fold](Modal/Fold.lean) |
| Can a different position charge help? | [Compatibility](Modal/Compatibility.lean), [Orbit](Modal/Orbit.lean), [Meridian](Modal/Meridian.lean) |
| What is the sharp worst-step error on one cycle? | [Minimax](Modal/Minimax.lean) |
| Which term survives a zero turn? | [Radial](Modal/Radial.lean) |
| What changes in a diagnostic or field update? | [Diagnostic](Modal/Diagnostic.lean), [Gauss](Modal/Gauss.lean) |

## Reproduce the method tests

The C++ sources belong to Smilei. The harness extracts three unmodified definitions from local source files after verifying Git blob IDs. The supporting objects provide a one-particle field layout. No external simulator or Python package is required for the tests. Commands below use a POSIX shell and an available C++17 compiler.

```sh
mkdir -p build
A=563c229a310174eadfa47fe102d9a6fe85756e37
B=1b017c92ca580146cfa3e3fa53353f03b617bfb6
upstream=https://raw.githubusercontent.com/SmileiPIC/Smilei
for rev in "$A" "$B"
do
  curl -fLsS "$upstream/$rev/src/Projector/ProjectorAM2Order.cpp" -o "build/$rev.cpp"
done
curl -fLsS "$upstream/$B/src/ElectroMagnSolver/MA_SolverAM_norm.cpp" -o build/ma.cpp
python3 tests/compile_methods.py "build/$A.cpp" build/ma.cpp build/earlier
python3 tests/compile_methods.py "build/$B.cpp" build/ma.cpp build/latest
python3 tests/verify.py build/latest --other build/earlier --output build/result.json
```

On Windows, use executable names ending in `.exe` and pass `--cxx path/to/zig.exe` if using Zig. The two solver blobs are identical. The recorded run used Python 3.14.3 with Zig 0.14.1 in C++17 mode, `-O1 -ffp-contract=off`, and seed 6422026. Cross-platform floating-point last bits may vary. The deterministic sample count is 20 and the default random count is 128.

The driver runs the pinned scalar diagnostic branch and then the field update. The check script tests each face difference, angular source, density, axis constraint, loop sum, sign of the Gauss increment and two postprocessed corrections. It uses 39,080 records per build. The absolute comparison threshold is $2\times10^{-12}$. The comparison concerns pointwise normalized quantities. It does not estimate the relative residual of a full plasma simulation.

An additional [stress run](checks/stress.json) used `--samples 512`, for 532 total steps and 143,960 records per build. It produced the same exact witnesses and no measured cross-version difference.

## Rebuild the paper

The figure is included. To regenerate it and rebuild the paper, install Python with ReportLab and the Tectonic engine.

```sh
python3 paper/paths.py
cd paper
tectonic --keep-logs main.tex
```

## Limits

The proof begins with the scalar operation and exact arithmetic. No floating-point compiler, full C++ semantics, particle pusher, vectorized or spectral branch, multi-patch exchange or filter is verified. The zero mode is excluded. The axis statements concern the imposed algebraic constraints. [Evidence notes](evidence/README.md) distinguish the earlier work, the version-specific findings, and the remaining uncertainty about priority.
