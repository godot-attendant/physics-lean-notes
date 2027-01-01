"""Read calibrated vector endpoints only. The figure is a diagnostic, not a time series."""
import csv
import hashlib
import math
from pathlib import Path
import sys
from urllib.request import urlopen

import fitz  # PyMuPDF 1.28.0

out = Path(__file__).resolve().parents[1] / "results"
out.mkdir(exist_ok=True)
url = "https://github.com/user-attachments/files/23198897/size_A.pdf"
pdf = Path(sys.argv[1]).read_bytes() if len(sys.argv) > 1 else urlopen(url, timeout=60).read()
assert hashlib.sha256(pdf).hexdigest() == "8026358d7bb33b40222af510a629ff1eb7f19eb18289979c19ac71e8371668b8"
doc = fitz.open(stream=pdf, filetype="pdf")
paths = doc[0].get_drawings()
Y = 1 / (2 * math.sqrt(math.pi))


def vertex(index, last=False):
    a = paths[index]["items"]
    assert a[0][0] == a[-1][0] == "l"
    return a[-1][2] if last else a[0][1]


def read(index, end, zero, one, step):
    v, a, b = vertex(index, end), vertex(zero), vertex(one)
    assert abs(v.x - vertex(264, end).x) < 0.001
    return (v.y - a.y) * step / (b.y - a.y)


def endpoint(end):
    t = 3125 + 200 * (vertex(264, end).x - vertex(273).x) / (vertex(289).x - vertex(273).x)
    S = read(264, end, 257, 259, 10)
    L = read(263, end, 257, 259, 10)
    dS = read(302, end, 294, 297, .5)
    dL = read(300, end, 294, 297, .5)
    H = S / math.sqrt(8)
    rel = read(136, end, 125, 127, .5)
    sep = read(138, end, 125, 127, .5)
    E = H * (1 - rel)
    G = E + Y * L
    Q = (L - G / Y) * dS / S - dL
    absQ = 10 ** (-3 + read(59, end, 20, 23, 1))
    state = read(99, end, 87, 89, 1)
    assert abs(sep - H * rel) < 0.0002 and abs(state - 2) < 0.001
    assert abs(abs(Q) - absQ) < 0.0001
    return dict(t=t, S00=S, lambda00=L, dS=dS, dLambda=dL, H=H, gap=rel,
                min_gap=read(135, end, 125, 127, .5), E=E, grid=G, state=state,
                min_speed=read(173, end, 167, 169, .05),
                min_comoving=read(174, end, 167, 169, .05),
                abs_error=absQ, reconstructed=Q, avg_separation=sep)


rows = [endpoint(e) for e in [False, True]]
start, finish = rows
assert abs(start["grid"] - finish["grid"]) < 0.0002
assert 2.53 < start["H"] < 2.54 and 7.22 < finish["H"] < 7.23
assert start["E"] > 2.4 and start["gap"] < .05 and finish["gap"] > .28
assert finish["t"] - start["t"] < 200
assert finish["H"] / start["H"] > 1.4**3
conditional = start["E"] * math.log((1 - start["gap"]) / (1 - finish["gap"])) / (
    Y * (finish["t"] - start["t"]))
print("conditional |Q| lower bound", conditional)
print("H ratio", finish["H"] / start["H"])
with (out / "endpoints.csv").open("w", encoding="utf8", newline="") as f:
    w = csv.DictWriter(f, fieldnames=start, lineterminator="\n")
    w.writeheader()
    for row in rows:
        w.writerow({k: f"{v:.9f}" for k, v in row.items()})
print((out / "endpoints.csv").read_text())
