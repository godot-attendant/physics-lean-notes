"""Check archive integrity and the recorded Lean audits, optionally rebuilding.

Examples (from this folder)
    python verify.py
    python verify.py thermal-discrimination
    python verify.py --lean --jobs 2 thermal-discrimination

With --lean, set up the pinned dependencies in each chosen study first.
See REPRODUCE.md. No Python packages are needed for this script.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_ROW = re.compile(r"'(.+?)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)")


def require(ok, why):
    if not ok:
        raise ValueError(str(why))


def checked(root):
    """Verify the manifest, tolerating extra local build products."""
    files = set()
    for line in (root / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        digest, name = line.split("  ", 1)
        path = PurePosixPath(name)
        require(re.fullmatch("[0-9a-f]{64}", digest), line)
        require(name and path.as_posix() == name and not path.is_absolute()
                and ".." not in path.parts and "\\" not in name and ":" not in name
                and name not in files, line)
        source = root / name
        require(source.resolve().is_relative_to(root) and not source.is_symlink(), source)
        require(hashlib.sha256(source.read_bytes()).hexdigest() == digest,
                f"Checksum mismatch for {source}")
        files.add(name)
    return files


def read_lines(path):
    return path.read_text(encoding="utf8").splitlines()


def audited(rows):
    return [s for s in rows if "depends on axioms" in s or "does not depend on any axioms" in s]


def execute(root, *args):
    """Use the Lake environment local to this study and surface any failed step."""
    proc = subprocess.run(args, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.decode("utf8", "replace")
    if proc.returncode:
        print(text, file=sys.stderr)
        proc.check_returncode()
    return text.splitlines()


def check_study(key, rebuild, jobs):
    root = HERE / key
    files = checked(root)
    require({"Audit.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "README.md", "POSITION.md", "paper/main.pdf", "paper/main.tex",
             "checks/axioms.txt", "checks/replay.txt", "checks/replay.py"} <= files, key)
    require(read_lines(root / "lean-toolchain") == ["leanprover/lean4:v4.36.0"], key)
    proofs = {f for f in files if f.endswith(".lean") and f != "Audit.lean"}
    modules = {f[:-5].replace("/", ".") for f in proofs}
    library, = [name for name in modules if "." not in name]
    require(all(mod == library or mod.startswith(library + ".") for mod in modules), key)
    replay = read_lines(root / "checks/replay.txt")
    require(replay and replay[-1] == "exit code 0", key + " replay exit")
    require(sorted(replay[:-1]) == sorted("replaying " + m for m in modules), key + " replay list")
    axioms = read_lines(root / "checks/axioms.txt")
    names = []
    for line in axioms:
        match = AXIOM_ROW.fullmatch(line)
        require(match, line)
        names.append(match[1])
        if match[2]:
            require(set(match[2].split(", ")) <= ALLOWED, line)
    requested = [line.split()[-1] for line in read_lines(root / "Audit.lean")
                 if line.startswith("#print axioms ")]
    require(names and names == requested and len(names) == len(set(names)), key + " audit names")
    declared = []
    for name in proofs:
        src = (root / name).read_text(encoding="utf8")
        declared.extend(re.findall(r"(?m)^(?:theorem|lemma)\s+([^\s:(]+)", src))
        require(not re.search(r"\b(unsafe|sorry|sorryAx|admit|axiom|native_decide|extern)\b", src),
                key + "/" + name)
    require(Counter(v.rsplit(".", 1)[-1] for v in names) ==
            Counter(v.rsplit(".", 1)[-1] for v in declared), key + " source declarations")
    if rebuild:
        print(f"Building and replaying {key}", flush=True)
        execute(root, "lake", "build", library)
        log = execute(root, "lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
        require(audited(log) == axioms, key + " new audit differs")
        log = execute(root, "lake", "env", sys.executable, "checks/replay.py", str(jobs))
        require([s for s in log if s.startswith("replaying ")] == replay[:-1], key + " new replay")
    print(f"{key:26} {len(modules)-1:3} proof modules   {len(names):4} named results")
    return len(modules) - 1, len(names)


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("study", nargs="*", help="study folder names, all by default")
    cli.add_argument("--lean", action="store_true", help="also run Lake, Lean and kernel replay")
    cli.add_argument("--jobs", type=int, default=2, help="concurrent replay workers")
    args = cli.parse_args()
    require(args.jobs > 0, "Use a positive number of workers")
    top = checked(HERE)
    available = {s.split("/")[0] for s in top if s.endswith("/SHA256SUMS")}
    selected = set(args.study) or available
    require(selected and selected <= available, "Available studies: " + ", ".join(sorted(available)))
    counts = [check_study(key, args.lean, args.jobs) for key in sorted(selected)]
    modules, results = map(sum, zip(*counts))
    print(f"Passed for {len(selected)} studies, {modules} proof modules, {results} named results.")
    print("Lean rebuilt and replayed." if args.lean else "Recorded evidence only. Use --lean to rebuild.")


if __name__ == "__main__":
    main()
