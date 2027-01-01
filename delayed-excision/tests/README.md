# Reproduction guide

Use an ordinary Python environment. The recorded run used Python 3.14.3, NumPy 2.4.3, SciPy 1.17.1, PyMuPDF 1.28.0, ReportLab 4.4.10 and GNU C++ 16.2.0. Run from the project root with Python assertions enabled.

```sh
python tests/tree.py
python tests/attachment.py
python tests/source.py
python paper/figures.py
cd paper
tectonic main.tex
```

The middle two scripts use public URLs by default. A local copy works with `python tests/attachment.py path/to/size_A.pdf` and `python tests/source.py path/to/snapshots`. In the latter directory each file lives at the relative key shown in the `sha256` object in [sources.json](sources.json), such as `live/ControlErrors/Size.cpp`. Use the exact upstream bytes, with no line-ending conversion. The C++ compiler defaults to `g++` or the executable named in `CXX`. Generated translation units and binaries go in a temporary directory below the current directory and are removed on exit.

## Adaptive tree

[tree.py](tree.py) sets up linear endpoint inequalities at nodes of a scenario tree. Two children model a flat or maximally rising history between report timestamps. Each child can choose a different continuation. Positive remaining time forces the minimum dwell. At a leaf the accumulated time must equal the common target. The program maximizes that target using SciPy and HiGHS. There is no input geometric recurrence or common calendar in this optimization. Compare against the exact rational command planner in [capacities.csv](../results/capacities.csv). The acceptance tolerance is 0.000002 time units.

There are 1,050 grid cases and ten additional tests. The grid varies depth, velocity, dwell, initial radial room and delay while sampling growth and band values from small finite lists. Each positive case exercises five globally consistent trajectories. At every checked knot the script inverts the advanced clock exactly by linear interpolation, checks the band and mass ratio with rational arithmetic, and allows a tolerance of 1e-12 for the characteristic diagnostic. The intermediate-time guarantee comes from Lean.

## Plotted diagnostic

[attachment.py](attachment.py) reads the [issue attachment](https://github.com/user-attachments/files/23198897/size_A.pdf) after checking its digest. The attachment is not redistributed. Use PyMuPDF 1.28.0 for the drawing indices. The horizontal calibration uses ticks 3125 and 3325. The upper plot uses a logarithmic scale. The radius and coefficient traces are calibrated against their own tick lines. We compare the first and last vertices using the coefficient convention in the pinned [Size.hpp](https://github.com/sxs-collaboration/spectre/blob/c05896b79b8795cd4eeeeb40d22778e046f8b838/src/ControlSystem/ControlErrors/Size.hpp#L621).

[endpoints.csv](../results/endpoints.csv) retains extra digits to reproduce the calculations. They do not describe measurement precision. Agreement in the inferred grid radius and the reported magnitude of the control error checks the extraction. Neither filtering nor the historical run configuration is recoverable from these endpoints.

## Two isolated state updates

[source.py](source.py) verifies all 18 source file digests in [sources.json](sources.json) before compiling the relevant version. The public revisions are [sxs-collaboration/spectre](https://github.com/sxs-collaboration/spectre/tree/c05896b79b8795cd4eeeeb40d22778e046f8b838) and [markscheel/spectre](https://github.com/markscheel/spectre/tree/d6417f58bc3da6459417a14cf19317cb20c6efbe). The tag `live` is a fixed revision, not a moving branch.

Unmodified source fragments supply the state arguments, crossing-time type and constructor, four drift helpers, the relative error, the radial characteristic and comoving statements, `DeltaR::update` and `DeltaR::control_error`, and the measurement-timescale routine. [sphere.cpp.in](sphere.cpp.in) supplies scalar fields at one point, radial component access, minimal state storage and the two getter interfaces. An unexpected change of state fails the run. Other state bodies, Charm++, surface integration, control averaging, map dynamics, the real timescale tuner and the crossing predictor are absent. The predicted crossing is a test input. The synthetic shift includes the grid velocity.

Rows of [branches.csv](../results/branches.csv) are selected for compact inspection. The driver checks every output. The suffixes 0 through 1000 are elapsed fractions in thousandths. `switch` denotes the rate change, `pred` denotes an injected earlier crossing, and `end_0` and `end_1` use the plotted coefficients with synthetic metric and control settings. The value −1 means no suggested timescale. The last column is a hypothetical next measurement interval if the tuner used a suggestion directly, or retained the original value in its absence.

The two traces fix a relative-gap setting of 0.15 in the draft, a damping time of 8, an update fraction of 0.3 and four measurements per update. The equal geometric path is traversed at two rates. The error caps differ from each other and from the source threshold. The additional 240 cases vary sign, damping, gap and option presence. The acceptance tolerance for the independent formulas is 1e-11. The comparison implements a branch check under controlled inputs and does not test a closed loop.
