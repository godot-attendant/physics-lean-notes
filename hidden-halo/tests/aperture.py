"""Integrate one fixed TAN aperture at three nested pixel resolutions.

Use the same verified release and discussion diff as nfw.py. The central
square always has the same physical sky footprint. No interpolation is used.
"""
import argparse
import csv
from pathlib import Path

import astropy.units as u
from gammapy.astro.darkmatter import NFWProfile
from gammapy.maps import WcsGeom
import numpy as np

from nfw import DIST, H, KPC, OUT, Probe, RS, full_square
from versions import exact_classes


def measure(cache):
    implementations = exact_classes(cache)
    reference = full_square(112)
    assert abs(full_square(72) / reference - 1) < 1e-11
    rows = []
    expected_area = None
    for scale in (1, 2, 4):
        n = 4 * scale
        geom = WcsGeom.create(npix=(n, n), binsz=H / scale, proj="TAN",
                              skydir=(0, 0), frame="galactic")
        # The four corners lie on the same tangent rays for every scale.
        lon, lat = geom.wcs.wcs_pix2world([scale - .5, 3*scale - .5],
                                          [scale - .5, 3*scale - .5], 0)
        corners = np.array([lon, lat])
        if expected_area is None:
            expected_area = corners
        np.testing.assert_allclose(corners, expected_area, atol=1e-11, rtol=0)
        for key, factory in implementations.items():
            probe = Probe(NFWProfile(r_s=RS*u.kpc))
            calc = factory(geom, probe, DIST*u.kpc, rmax=OUT*u.kpc, annihilation=True)
            arr = calc.compute_jfactor().to_value("GeV2 cm-5") / KPC
            central = arr[scale:3*scale, scale:3*scale]
            assert central.shape == (2*scale, 2*scale)
            estimate = float(central.sum())
            result = dict(code=key, pixels_across_map=n, binsz_deg=H/scale,
                          aperture_pixels=int(central.size),
                          min_r_pc=probe.closest * 1000, rays=probe.rays,
                          density_evals=probe.density, estimate=estimate,
                          reference=reference, signed_pct=100*(estimate/reference - 1))
            print(result, flush=True)
            rows.append(result)
    return rows


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cache", nargs="?", type=Path,
                     help="Optional directory with reference.py and comment.diff")
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    rows = measure(args.cache)
    if args.output:
        args.output.parent.mkdir(exist_ok=True, parents=True)
        with args.output.open("w", encoding="ascii", newline="") as f:
            out = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
            out.writeheader()
            out.writerows(rows)


if __name__ == "__main__":
    main()
