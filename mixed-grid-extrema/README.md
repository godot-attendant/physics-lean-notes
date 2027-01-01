# Sharp whole-cell excursions under mixed quadrature checks

[Collection](../README.md) · [Scope and prior work](POSITION.md)

[Paper](paper/main.pdf) · [Lean statements](CellGrid/Sharp.lean) · [Audit](Audit.lean) · [Motivating discussion](https://github.com/geodynamics/aspect/issues/7287#issuecomment-7282582954)

For a scalar tensor polynomial on the reference cube, suppose every sample on the union of mixed Gauss and Lobatto grids is in [0,1]. How far can its value lie outside this interval? Each grid has one Lobatto axis and Gauss nodes along the others, using degree plus one nodes per axis.

| Degree per coordinate | Square | Cube |
| --- | ---: | ---: |
| 1 | (√3 − 1)/2 | 1 |
| 2 | 2/3 | 20/9 |

These maxima are attained. For instance, (1 + √3 xy)/2 passes all degree-one samples on the square. The corner (1,1) gives the upper excursion in the table. Checking all vertices suffices at degree one. Degree two admits interior overshoot even after these extra tests.

## Scope

The Lean results `degree_one` and `degree_two` prove the centered bounds and exhibit extremizers. `translate` converts the bound to progress values. The paper gives the additional geometric argument on the minimum number of fixed supplementary samples, using supporting results in [Guards](CellGrid/Guards.lean). The LPs, C++ behavior and any interpretation of simulation data are outside the formal proof.

The [source snapshot](https://github.com/geodynamics/aspect/blob/e06719a2808c149593cfbe05b0d5e9fc60381faf/source/simulator/helper_functions.cc#L1391-L1486) supplies the grid. The [discussion of evaluation points](https://github.com/geodynamics/aspect/issues/7287#issuecomment-7312902913) and [PR 7319](https://github.com/geodynamics/aspect/pull/7319) give practical context. These worst-case inputs need not occur in the original computation. No full ASPECT simulation was run.

## Reproduce

From this study directory with Elan and Python installed, use the pinned Lake manifest and toolchain.

```sh
lake exe cache get
lake build CellGrid
lake env lean -DwarningAsError=true Audit.lean
lake env python checks/replay.py 3
```

For independent checks, install NumPy 2.6.0 and SciPy 1.18.1. The source test uses a C++17 compiler (tested with GCC 16.2) and checks the input digest before extracting the original blocks. Use a simple ASCII path with MinGW.

```sh
mkdir -p build
curl -fL https://raw.githubusercontent.com/geodynamics/aspect/e06719a2808c149593cfbe05b0d5e9fc60381faf/source/simulator/helper_functions.cc -o build/helper_functions.cc
python -B tests/isolated.py build/helper_functions.cc --save build/isolated.csv
python -B tests/extrema.py --save build/extrema.json
```

Compare with [20 isolated cases](checks/isolated.csv) and [408 optimization runs](checks/extrema.json). Numerical differences can depend on the solver. The linear programs optimize unrestricted tensor coefficients under the sample inequalities. They do not assume the analytic extremizer.

To regenerate the figures and paper with ReportLab 4.4.10 and Tectonic 0.17.0, run `python paper/figures.py` from this directory, then `tectonic --keep-logs main.tex` from `paper/`.

## Related work

[Continuous bounds for DG](https://arxiv.org/abs/2401.03089), [alternative strategies](https://arxiv.org/abs/2404.12965), [finite element bounds](https://arxiv.org/abs/2504.11688), [cell-average decomposition](https://arxiv.org/abs/2212.05045), [polynomial meshes](https://arxiv.org/abs/2311.18656) and [weakly admissible meshes](https://arxiv.org/abs/0902.0215) inform the comparison. The narrower question here concerns sharp constants for this specific union of grids. The search did not establish priority. This independent working paper has not been peer reviewed.
