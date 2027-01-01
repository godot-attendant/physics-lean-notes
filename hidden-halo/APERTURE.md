# One central aperture at three map resolutions

A direct integration check for [the proposed JFactory change](https://github.com/gammapy/gammapy/issues/7091#issuecomment-7658678454) in the [map reuse discussion](https://github.com/gammapy/gammapy/issues/7091). The question is how much annihilation flux is already present in a fixed aperture before a map is interpolated or reprojected.

## Setup

Use a centered Galactic TAN projection and an even number of pixels along each axis. The cusp falls at a common corner of four pixels. The reference aperture is the central square with tangent-plane coordinates between −0.05° and +0.05° along each axis. Halving the pixel size doubles the number of pixels along each axis. Every sum therefore covers the same aperture. The test checks corner coordinates after the WCS transformation.

The source is a spherical NFW profile with scale radius 0.18 kpc, distance 76 kpc, line-of-sight cutoff radius 1 kpc and Gammapy's default density normalization. The signed error is $100(J_{\rm map}/J_{\rm ref}-1)$, with the integrated values summed directly. The proposal uses its default `pixel_rtol=0.01`. No angular interpolation is involved.

| Pixel side | Full map | Aperture | Gammapy 2.2 | Proposed diff | Closest radius in diff |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0.05° | 4 × 4 | 2 × 2 | −47.22% | −1.40% | 0.36638 pc |
| 0.025° | 8 × 8 | 4 × 4 | −27.08% | −1.07% | 0.36638 pc |
| 0.0125° | 16 × 16 | 8 × 8 | −14.48% | −0.83% | 0.36638 pc |

The nearest radius is the minimum recorded by a wrapper around the profile, over the whole map. Refining the map improved the sum even where the innermost sampled radius barely changed. It is useful to log both numbers. A small change in a sum on its own cannot exclude a contribution from an entirely unsampled core. This example does not set an error rate for other targets, other center placements, PSF convolution or map reprojection.

## Independent reference

[`full_square`](tests/nfw.py) splits the aperture into eight equal sectors. For azimuth $\phi$ measured from a side normal, the edge has tangent radius $h=\mathrm{rad}(0.05^\circ)/\cos\phi$ and maximum impact parameter $b_{\max}=Dh/\sqrt{1+h^2}$. It uses $b=b_{\max}s^3$ and a line coordinate $b\sinh(t)$ about closest approach, with the finite cutoff imposed on the spherical radius. The area element is $b\,db\,d\phi/(D^2\sqrt{1-(b/D)^2})$. Quadrature orders 72 and 112 agree to relative error below $10^{-11}$. This comparison checks numerical convergence, without certifying the quadrature in Lean.

## Reproduce

Use the environment in the [study README](README.md). From this directory run

```sh
python -B tests/aperture.py --output local-aperture.csv
```

[The six rows](results/aperture.csv) include unrounded estimates, reference values, profile calls and density evaluations. The two flux columns use the numerical convention of [the NFW test](tests/nfw.py), dividing the values in GeV² cm⁻⁵ by the number of cm per kpc. That scale cancels in all relative errors.

[The loader](tests/versions.py) fetches the pinned release source and the public comment, verifies their hashes, applies the diff, checks the resulting hash and executes the comparison class in memory. For an offline run pass a directory containing the same `reference.py` and `comment.diff` as the first argument. Inspect the loader and inputs before executing third-party code.
