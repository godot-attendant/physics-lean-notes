"""Compile isolated SpECTRE bodies from two pinned snapshots. No tree modifications."""
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
from urllib.request import urlopen

here = Path(__file__).resolve().parent
out = here.parent / "results"
out.mkdir(exist_ok=True)
refs = json.loads((here / "sources.json").read_text())
Y = .5 / math.sqrt(math.pi)
K = math.sqrt(8)


def source(branch):
    repo, revision = refs["commits"][branch]
    src = {}
    for name, digest in refs["sha256"].items():
        tag, rel = name.split("/", 1)
        if tag != branch:
            continue
        if len(sys.argv) > 1:
            raw = (Path(sys.argv[1]) / name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/{repo}/{revision}/src/ControlSystem/{rel}"
            raw = urlopen(url, timeout=60).read()
        assert hashlib.sha256(raw).hexdigest() == digest, name
        src[Path(rel).name] = raw.decode()

    def piece(f, start, end="\n}"):
        data = src[f]
        i = data.index(start)
        j = data.index(end, i) + len(end)
        return data[i:j] + "\n"

    data = [
        piece("State.hpp", "struct StateUpdateArgs {", "\n};"),
        piece("State.hpp", "struct ControlErrorArgs {", "\n};"),
        piece("Info.hpp", "struct CrossingTimeInfo {", "\n};"),
        piece("Info.cpp", "CrossingTimeInfo::CrossingTimeInfo("),
        piece("Size.cpp", "double control_error_delta_r("),
        piece("CalculateMeasurementTimescales.cpp", "template <size_t DerivOrder, bool AllowDecrease>"),
    ]
    methods = [
        piece("DeltaRDriftInward.cpp", name)
        for name in ["double target_speed_for_inward_drift(", "bool should_activate_inward_drift(",
                     "bool ok_to_return_to_state_deltar(",
                     "bool should_transition_from_state_delta_r_to_inward_drift("]
    ] + [piece("DeltaR.cpp", "std::string DeltaR::update("),
         piece("DeltaR.cpp", "double DeltaR::control_error(")]
    speed = piece("Error.cpp", "get(characteristic_speed_on_excision_boundary) =",
                  "const double min_comoving_char_speed = min(get(comoving_char_speed));")
    assert "avg_relative_delta_r" in src["Size.hpp"]
    if branch == "draft":
        assert "approx_max_relative_delta_r.has_value()" in src["Error.cpp"]
    cpp = (here / "sphere.cpp.in").read_text(encoding="utf8")
    return cpp.replace("/* DATA */", "".join(data)).replace(
        "/* METHODS */", "".join(methods)).replace("/* SPEED */", speed)


def run(branch, path, samples):
    cpp = path / f"sphere-{branch}.cpp"
    exe = cpp.with_suffix(".exe")
    cpp.write_text(source(branch), encoding="utf8")
    env = dict(os.environ, TEMP=str(path), TMP=str(path), TMPDIR=str(path))
    sp.run([os.environ.get("CXX", "g++"), "-DDRAFT=" + str(int(branch == "draft")),
            "-std=gnu++20", "-O2", "-ffp-contract=off", str(cpp), "-o", str(exe)],
           env=env, check=True)
    data = "".join(" ".join(map(str, inputs)) + "\n" for _, inputs in samples)
    lines = sp.run([str(exe)], input=data, text=True, capture_output=True,
                   check=True, env=env).stdout.splitlines()
    assert len(lines) == len(samples)
    return [list(map(float, line.split())) for line in lines]


def witness(q, switch=10.5, z=11.25):
    # H = 10 exp(kt) until the rate g = k*switch, then linear.
    E = 9
    k = Y*q/E
    g = k*switch
    cut = math.log(switch/10)/k
    T = cut + (z-switch)/g

    def H(t):
        if t <= 0:
            return 10.
        if t < cut:
            return 10*math.exp(k*t)
        return switch + g*(t-cut)

    def sample(t):
        # F(t+E)=H(s), s+H(s)=t+E. Includes the constant past.
        l, h = t+E-H(t), t
        for _ in range(62):
            m = (l+h)/2
            if m+H(m) < t+E:
                l = m
            else:
                h = m
        s = (l+h)/2
        assert abs(s+H(s)-t-E) < 1e-9
        x = H(s)/E
        assert x >= (g+1/.9)/(1+g) - 1e-12
        return (K*H(t), K*min(g, k*H(t)), (2.-E)/Y, 0., 2., x, 8., .15, -1.)
    return T, cut, g, sample


def cases():
    rows = []
    for q in (.0009, .0011):
        T, cut, g, sample = witness(q)
        print(f"cap {q}   duration {T:.9f}   switch {cut:.9f}   g {g:.12f}")
        for i in range(1001):
            rows.append((f"{q}_{i}", sample(i*T/1000)))
        rows.append((f"{q}_switch", sample(cut)))
        rows.append((f"{q}_pred", sample(T)[:-1] + (.75,)))
    # At t=0 rescale Hdot to scan signs, small and large gaps, and short damping times.
    for gap in [.004, .02, .07, .149, .18, .22]:
        for q in [-.005, -.0005, .0005, .005]:
            for tau in [.6, 1., 1.2, 8., 30.]:
                for limit in [-1., .15]:
                    E = 10*(1-gap)
                    Hdot = .005
                    u = Y*q+(1-gap)*Hdot
                    rows.append((f"grid_{len(rows)}", (10*K, Hdot*K, (2.-E)/Y,
                                -u/Y, 2., 10/E, tau, limit, -1.)))
    # Attachment endpoints test only the coefficient error. Metric and controls are synthetic.
    with (out / "endpoints.csv").open() as f:
        for i, row in enumerate(csv.DictReader(f)):
            z = tuple(float(row[n]) for n in ["S00", "dS", "lambda00", "dLambda", "grid"])
            rows.append((f"end_{i}", z+(1.2, 8., .15, -1.)))
    return rows


def expect(branch, raw):
    S, Sd, L, Ld, G, x, tau, limit, pred = raw
    ratio = (G - Y*L)/(S/K)
    Q = (-Y*Ld-ratio*Sd/K)/Y
    char = math.sqrt(1+x)*(-Y*Ld-(1-x)/(1+x))
    moving = math.sqrt(1+x)*(ratio*Sd/K-(1-x)/(1+x))
    assert char > 0 and moving > 0 and abs(abs(Q)-.001) > 1e-7
    suggest = -1.
    if 0 < pred < tau:
        suggest = pred
    elif abs(Q) > .001:
        suggested = .99*tau
        weight = min(1., max(0., ((1-ratio)/limit-.05)/.95)) if (
            branch == "draft" and limit > 0) else 0.
        suggest = suggested-weight*max(0., suggested-1.)
    return Q, char, moving, suggest, .075*(suggest if suggest > 0 else tau)


def check():
    samples = cases()
    show = []
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        for branch in refs["commits"]:
            actual = run(branch, Path(tmp), samples)
            errors = []
            for (label, raw), got in zip(samples, actual, strict=True):
                target = expect(branch, raw)
                error = max(abs(a-b) for a, b in zip(got, target, strict=True))
                assert error < 1.e-11, (label, got, target)
                errors.append(error)
                if label.startswith("0.0009_") and "pred" not in label:
                    assert got[3] == -1.
                if label.startswith("0.0011_") and "pred" not in label:
                    assert got[3] > 0
                if label.startswith("end_") or label.split("_")[-1] in [
                        "0", "250", "500", "750", "1000", "switch", "pred"]:
                    show.append([branch, label] + [f"{x:.10f}" for x in got])
            print(branch, len(actual), "calls, largest discrepancy", max(errors))
    with (out / "branches.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["revision", "case", "Q", "char", "comoving",
                    "suggestion_or_neg1", "hypothetical_dt"])
        w.writerows(show)
    print((out / "branches.csv").read_text())


if __name__ == "__main__":
    check()
