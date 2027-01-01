# Validation record

The root README gives commands. This run used Python 3.14.3, the packages in [requirements.txt](../requirements.txt), single-threaded BLAS and Tectonic 0.17.0+20260731. The Lean audit and independent import replay have separate logs. SVG or bitmap data are not needed to rebuild any plot.

## Exact nonunital fixture

```text
diamond norm 1453/10400 ground weight 19/52 bare norm 0.11136409109005
x = 0.000000000   trace norm = 0.105000000000
x = 0.500000000   trace norm = 0.136519702521
x = 1.000000000   trace norm = 0.035000000000
x = 0.365384615   trace norm = 0.139711538462
SCS optimal 0.139711538464 0.365384616
CLARABEL optimal 0.139711534501 0.365376985
```

These last two rows refer to the unweighted difference. A flat objective near the maximum makes the primal population more sensitive than the optimum value. The exact certificate is in [Fixture.lean](../Probe/Fixture.lean).

## Population and prior probes

```text
different baths 4111 rational priors 19 exported enclosures
common bath 30 pairs incl. equality 15563 exact comparisons
complex rational crossings 4096, maximum binary64 bias discrepancy 2.22045e-16

equal-prior damping cases 10201 maximum error 3.33067e-16
Cirq grids 25 + 79, invalid inputs 8 scale checks 5
attained            8237 8.8818e-16
bare_attained       8237 8.8818e-16
bare_vertex         8237 6.6613e-16
direct_search       1069 6.6613e-16
flag_false          5049 0
label_swap          8237 1.1102e-16
level_swap          8237 0
roundtrip           8237 6.1062e-16
violations          8237 7.7716e-16
samples 8237
```

The violations column reports the largest numerical excess over several exact upper bounds. Tests fail at 3e-12 for the pointwise matrix checks or 2e-10 for direct bounded scalar search. Rounding the rational reference endpoints to double precision is part of the error in the complex comparison.

## Full SDP

```text
CLARABEL 557 {'optimal': 557} {}
max error 1.945289e-08, max primal infeasibility 4.621337e-10
SCS 557 {'optimal': 557} {}
max error 1.77426e-07, max primal infeasibility 2.843134e-07
```

The curly braces after the status count record warnings by message. There were none in these runs. The test fails if the bias error or infeasibility reaches 2e-6. The exact examples may have much smaller physical gaps. Using a fixed numerical tolerance to count connected components would be unsound.

## Fixed average signal energy

```text
population SDP and LP 301 worst SDP discrepancy 1.222607e-08
max constraint violation 3.95641e-09 warnings 1
max grid separation violation 8.437695e-15
computed zero-bound matches 135 max LP difference 8.437695e-15
```

Case `phase_0251` yielded an initial `optimal_inaccurate` status at population 61/256. The original value 0.21477846990725208 is retained in rounded form in the [case file](../results/population.csv). Its direct eigenvalue score was 0.2147784780860993. A fresh SCS solve returned 0.21477847808610986 with optimal status. The script rechecks any such cases. The grid test uses 257 allowed populations. It is a falsification check for the continuum theorem, whose proof uses a uniform affine support.

## Optional upstream syntax-tree check

Point `python tests/upstream.py PATH_TO_CIRQ` at a checkout of [c4962083ae3b](https://github.com/quantumlib/Cirq/tree/c4962083ae3bf0a360de4c30ccbbd12499da8d21). It only reads the two Python source files and the installed Cirq functions. It does not import or execute the checkout.

```text
1.8.0
_kraus_ True
kraus_to_choi True
```

## Document check

After regenerating the figures from the supplied code and compiling the paper in a separate directory, all 30 pages matched in extracted text, link targets and rendered pixels. Poppler reported missing system display fonts for Symbol and ArialUnicode while generating preview images. Visual inspection showed no missing math symbols. The final log reported no overfull boxes or missing characters.
