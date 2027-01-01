"""Check a bilinear field with a strict margin at every mixed sample.

Supply the same pinned helper_functions.cc as for isolated.py.
The scaffolding comes from that test. The node generation and
troubled-cell comparison blocks come directly from the checked source.
"""
import argparse
import hashlib
import math
import os
from pathlib import Path
import subprocess
import tempfile

from isolated import BLOB, HEAD


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    src = args.source.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(src).hexdigest() != BLOB:
        raise ValueError("Source differs from the pinned helper_functions.cc")
    lines = src.decode().splitlines(keepends=True)
    program = HEAD + "".join(lines[1399:1486]) + r"""
    auto u = [](double xi, double eta) {
      return 0.5 + 0.8 * (2*xi-1) * (2*eta-1);
    };
    std::vector<double> values;
    for(const auto &p : quadrature_points) values.push_back(u(p(0),p(1)));
    double min_solution_exact_global=0, max_solution_exact_global=1;
    bool flag=false;
""" + "".join(lines[1554:1560]) + r"""
              flag=true;
            }
    std::cout << std::setprecision(17) << values.size() << " "
              << min_solution_local << " " << max_solution_local << " "
              << flag << " " << u(0,1) << " " << u(1,1) << "\n";
}
int main() { trial<2>(1,0,1.); }
"""
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as folder:
        path = Path(folder)
        code = path / "vertex.cc"
        code.write_text(program, encoding="utf8")
        exe = path / ("vertex.exe" if os.name == "nt" else "vertex")
        env = dict(os.environ, TEMP=folder, TMP=folder, TMPDIR=folder)
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O1",
                        str(code), "-o", str(exe)], check=True, env=env)
        row = subprocess.check_output([str(exe)], text=True).strip().split()
    expect = [8, 0.5-0.8/math.sqrt(3), 0.5+0.8/math.sqrt(3), 0, -0.3, 1.3]
    if len(row) != len(expect) or any(not math.isclose(float(u), v, rel_tol=0,
        abs_tol=1e-14) for u, v in zip(row, expect)):
        raise AssertionError(row)
    print("samples,min,max,flag,corner01,corner11")
    print(",".join(row))


if __name__ == "__main__":
    main()
