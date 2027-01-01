# A larger-weight root can fall between the two searches

[Reproduction in Python](tests/cp/seam.py) · [Isolated Fortran comparison](tests/cp/README.md) · [All four examples](results/examples.csv) · [Upstream discussion](https://github.com/cp2k/cp2k/issues/6697#issuecomment-7313037402)

## An exact two-root input

Use eV throughout. Let $E_0=1$, $d=1.502$, $w=1/4$, $P=E_0+wd$, and $E_{\rm ref}=E_0+(1-w)d$. With zero shifts, define

$$
\Sigma^c(E)=\frac{w(1-w)d^2}{E-P},\qquad
F(E)=E-E_{\rm ref}-\Sigma^c(E)=\frac{(E-E_0)(E-E_0-d)}{E-P}.
$$

The two roots are 1 and 2.502. Their weights $1/F'(E)$ are 0.25 and 0.75. The exact centers in the following argument are idealized. The largest difference between a computed Newton center and its corresponding local root in the four examples is less than 0.01 meV. The CSV records each value.

At $E_{\rm DFT}=0.994$, the wide scan begins at −7.006 eV. The step is 0.010 eV. The [midpoint test](https://github.com/cp2k/cp2k/blob/e6a351495c8c6ecba350bcab9ac899ece0ab4396/src/rpa_gw.F#L4919-L4934) skips [2.494, 2.504] because its midpoint 2.499 lies within 1.5 eV of the Newton solution. The local scan ends near 2.500. Neither test gets to refine the 2.502 root.

Changing only the starting energy to 0.998 places the same root in [2.498, 2.508]. Its midpoint 2.503 passes the wide test. This changes the flag on this example while leaving the local solution unchanged.

## Two checks

Run `python -B tests/cp/seam.py`. This independent rational calculation verifies the roots, weights, the positions of the four relevant cells and the flags recorded for the Padé control and all three Nevanlinna fits. It does not compile Fortran or simulate roundoff.

| Control | Relevant cell in eV | Midpoint | Original flag | Clipped flag |
| --- | --- | ---: | ---: | ---: |
| Right join | [2.494, 2.504] | 2.499 | 0 | 1 |
| Left join | [1.497, 1.507] | 1.502 | 0 | 1 |
| Above upper limit | [5.994, 6.004] | 5.999 | 1 | 0 |
| Right join, shifted | [2.498, 2.508] | 2.503 | 1 | 1 |

For an independent source run, use `python -B tests/cp/check.py --examples` as described in the [compiler guide](tests/cp/README.md). On 1 January 2027 the six files in [the source manifest](tests/cp/build.py) were also obtained at [a later commit](https://github.com/cp2k/cp2k/tree/e6a351495c8c6ecba350bcab9ac899ece0ab4396). Every file matched its pinned SHA-256 digest, and the later run reproduced all three output files byte for byte. To test that revision from a local source tree, pass `--source PATH` with the directory above `src`. Preserve LF line endings.

The [clipping experiment](tests/cp/clip.inc) only treats geometric coverage of the scan windows. A cell can still contain a singularity or several roots. All inputs are synthetic. No GW100 calculations were performed.
