"""Independent shape-space checks for compiled single-particle drivers.

No dependence on NumPy, mesh files or the Python bindings of Smilei.
Every coordinate in the input is expressed in local mesh units.
"""
from dataclasses import dataclass
from pathlib import Path
import argparse
import cmath
import json
import math
import random
import subprocess

TOL = 2e-12
SEED = 6422026


@dataclass(frozen=True)
class Point:
    x: float
    r: float
    z: complex


@dataclass(frozen=True)
class Step:
    a: Point
    b: Point
    dl: float = 1.
    dr: float = 1.
    dt: float = .5
    q: float = 1.

    def line(self, number):
        return ' '.join(map(str, (number, self.a.x, self.a.r, self.a.z.real, self.a.z.imag,
                                  self.b.x, self.b.r, self.b.z.real, self.b.z.imag,
                                  self.dl, self.dr, self.dt, self.q))) + '\n'


def steps(samples):
    z = complex(1599, 80)/1601
    v = [Point(4, 4, z.conjugate()), Point(4, 4, z),
         Point(4, 4.25, z), Point(4, 4.25, z.conjugate())]
    for a, b in zip(v, v[1:] + v[:1]):
        yield Step(a, b)
    yield Step(Point(4, .25, 1.), Point(4, .625, 1.))
    yield Step(Point(4, .625, 1.), Point(4, .25, 1.))
    yield Step(Point(4, .125, 1.), Point(4, .125, 1j))
    yield Step(Point(4, .5, 1.), Point(4.5, 1.25, 1.))
    yield Step(Point(4, 2, 1.), Point(4, 2, 1.))
    yield Step(Point(4.44, 3.48, 1.), Point(4.56, 3.52, z))
    yield Step(Point(4, .01, 1.), Point(4, .01, cmath.exp(3.14j)))
    yield Step(Point(4.3, .02, z), Point(3.78, .18, -1j), .7, 1.25, .4, -.75)
    w = [Point(4, .25, 1.), Point(4, .625, 1.),
         Point(4.25, .625, 1.), Point(4.25, .25, 1.)]
    for a, b in zip(w, w[1:] + w[:1]):
        yield Step(a, b)
    for old, new in [(z, z.conjugate()), (z.conjugate(), z), (z, z), (z.conjugate(), z.conjugate())]:
        yield Step(Point(4, 4, old), Point(4, 4.25, new))
    rng = random.Random(SEED)
    for k in range(samples):
        x = rng.uniform(3.1, 6.45)
        r = rng.uniform(.005, .49 if k % 3 == 0 else 8.45)
        a = rng.uniform(-math.pi, math.pi)
        b = a + rng.uniform(-2.9, 2.9) / (1 + 5*r)
        yield Step(Point(x, r, cmath.exp(1j*a)),
                   Point(x + rng.uniform(-.88, .88), max(.006, r + rng.uniform(-.84, .84)),
                         cmath.exp(1j*b)), rng.uniform(.45, 1.5), rng.uniform(.32, 1.7),
                   rng.uniform(.1, .7), rng.choice([-1, 1]) * rng.uniform(.25, 2.1))


def spline(d):
    t = abs(d)
    return .75 - t*t if t <= .5 else .5 * max(0., 1.5-t)**2


def decode(line):
    values = line.split()
    key = tuple(map(int, values[:5]))
    row = [complex(float(x), float(y)) for x, y in zip(values[5::2], values[6::2])]
    if len(row) != 7 or len(values) != 19:
        raise ValueError(line)
    return key, row


def evaluate(exe, sample):
    records = {}
    stream = ''.join(t.line(k) for k, t in enumerate(sample))
    result = subprocess.run([str(exe.resolve())], input=stream, encoding='ascii',
                            stdout=subprocess.PIPE, check=True)
    for line in result.stdout.splitlines():
        key, row = decode(line)
        if key in records:
            raise ValueError(key)
        records[key] = row
    return records


def check(records, sample):
    maxima = {}
    counts = {'signed_nonaxis': 0, 'positive_folded': 0, 'axis': 0}
    raw, fixed, oriented, grid = {}, {}, {}, {}

    def same(label, actual, reference=0):
        err = abs(actual-reference)
        if not math.isfinite(err) or err > TOL:
            raise AssertionError((key, label, actual, reference, err))
        maxima[label] = max(maxima.get(label, 0.), err)

    field, midQ, current = {}, {}, {}
    expected = 0
    for k, s in enumerate(sample):
        ix = math.floor(s.a.x+.5)
        ir = math.floor(s.a.r+.5)
        expected += 4 * 5 * ((ir+5)+(ir+3))
        for m in range(1, 5):
            for fold in (0, 1):
                for i in range(ix-2, ix+3):
                    for j in range(0 if fold else -2, ir+3):
                        if (k, m, fold, i, j) not in records:
                            raise AssertionError(('missing', k, m, fold, i, j))
    if len(records) != expected:
        raise AssertionError((len(records), expected))

    for key, values in records.items():
        k, m, fold, i, j = key
        s = sample[k]
        a, b = s.a, s.b
        rho, l0, l1, r0, r1, t, field_div = values
        if not j:
            if fold:
                counts['axis'] += 1
                same('axis_density', rho)
                same('axis_longitudinal', abs(l0)+abs(l1))
                if m == 1:
                    t1 = records[k, m, fold, i, 1][5]
                    same('axis_m1_T', 3*t+4j*r1+t1)
                    same('axis_m1_R', (r0+r1)/2-1j*t)
                else:
                    same('axis_higher_T', t)
                    same('axis_higher_R', r0+r1)
            continue
        counts['positive_folded' if fold else 'signed_nonaxis'] += 1
        g = (a.z * cmath.sqrt(b.z*a.z.conjugate()))**m
        xa, xb = spline(a.x-i), spline(b.x-i)
        ya, yb = spline(a.r-j), spline(b.r-j)
        ma, mb = (spline(a.r+j), spline(b.r+j)) if fold else (0., 0.)
        ua, ub = xa*(ya-ma), xb*(yb-mb)
        dz = ub*b.z**m - ua*a.z**m
        B = ub*(b.z**m-g) - ua*(a.z**m-g)
        ghost = -g * (xa+xb)/2 * (mb-ma)
        ratio = (a.r+b.r)/(2*abs(j))
        weight = abs(j)*s.dr/(2*s.q)
        L = (l1-l0) * s.dt*weight/s.dl
        F = (abs(j+.5)*r1 - abs(j-.5)*r0) * s.dt/(2*s.q)
        T = 1j*m*s.dt*t/(2*s.q)
        same('midpoint_density', rho*weight, ub*g)
        same('axial_div', L, -g*(xb-xa)*(ya+yb-ma-mb)/2)
        same('radial_div', F, -g*(xa+xb)/2*(yb-ya+mb-ma))
        same('angular_term', T, ratio*B)
        R = dz + L + F - T
        same('defect_formula', R, (1-ratio)*B + 2*ghost)
        if fold:
            same('div_curl_cancellation', field_div, -(L+F-T))
            same('gauss_defect', field_div-dz, -R)
        # Two distinct alternatives. These are postprocessing tests.
        # For orientation reversal, take both reflected faces from the raw record.
        F2 = F
        if fold and j <= 2:
            reflected = records[k, m, 0, i, -j]
            F2 += 2*(abs(j+.5)*reflected[3]-abs(j-.5)*reflected[4])*s.dt/(2*s.q)
        t2 = t/ratio + (2*s.q)/(1j*m*s.dt)*(2*ghost)
        same('fixed_faces_balance', dz+L+F-1j*m*s.dt*t2/(2*s.q))
        same('oriented_faces_balance', dz+L+F2-T/ratio)
        if fold and m == 1 and i == 4 and k < 20:
            raw[k, j] = R
            field[k, j] = field_div-dz
            midQ[k, j] = rho*weight
            current[k, j] = L+F-T
            fixed[k, j] = dz+L+F-1j*m*s.dt*t2/(2*s.q)
            oriented[k, j] = dz+L+F2-T/ratio
            grid[k, j] = dz+L+F-T/ratio

    cycle = sum(raw[k, 4] for k in range(4))
    same('cycle_exact', cycle, 1j*165/51232)
    same('radial_exact', raw[4, 1], 3/64)
    same('grid_only_radial', grid[4, 1], 3/64)
    same('radial_reverse', raw[5, 1], -3/64)
    same('fixed_faces_example', fixed[4, 1])
    same('oriented_example', oriented[4, 1])
    merid = sum(raw[k, 1] for k in range(12, 16))
    same('meridian_exact', merid, 1/256)
    contrast = raw[16, 4] + raw[17, 4] - raw[18, 4] - raw[19, 4]
    same('cross_difference', contrast, -3/819712)
    for start, j in [(0, 4), (12, 1)]:
        ids = list(range(start, start+4))
        endpoint = sum(raw[k, j] for k in ids)
        same('gauss_cycle', sum(field[k, j] for k in ids), -endpoint)
        same('diagnostic_cycle', sum(midQ[k, j]-midQ[prev, j]+current[k, j]
                                     for k, prev in zip(ids, ids[-1:]+ids[:-1])), endpoint)
    return {'steps': len(sample), 'modes': [1, 2, 3, 4], 'rows': len(records),
            'checks': counts, 'max_absolute_errors': maxima,
            'loop_sum': [cycle.real, cycle.imag],
            'meridian_sum': [merid.real, merid.imag],
            'four_step_contrast': [contrast.real, contrast.imag],
            'radial_defect': [raw[4, 1].real, raw[4, 1].imag]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('driver', type=Path)
    parser.add_argument('--other', type=Path)
    parser.add_argument('--samples', type=int, default=128)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    sample = list(steps(args.samples))
    data = evaluate(args.driver, sample)
    result = check(data, sample)
    if args.other:
        other = evaluate(args.other, sample)
        check(other, sample)
        result['maximum_cross_build_field_difference'] = max(
            abs(x-y) for key in data for x, y in zip(data[key], other[key]))
        if result['maximum_cross_build_field_difference'] > TOL:
            raise AssertionError('nonzero modes changed')
    result['absolute_tolerance'] = TOL
    result['random_seed'] = SEED
    text = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + '\n'
    print(text, end='')
    if args.output:
        args.output.write_text(text, encoding='utf-8', newline='\n')


if __name__ == '__main__':
    main()
