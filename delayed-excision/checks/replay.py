"""Run the Lean distribution's replayFromImports in one process per module."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
lib = 'Excision'
names = [lib + '.' + p.stem for p in sorted((root/lib).glob('*.lean'))] + [lib]


def run(module):
    env = dict(os.environ, PACKAGE_REPLAY_TARGET=module, LEAN_NUM_THREADS='2')
    result = subprocess.run(['lean', '-j2', str(probe)], cwd=root, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout.decode('utf8', errors='replace')
    if result.returncode or ('checked ' + module) not in out.splitlines():
        raise RuntimeError((module, result.returncode, out[-1000:]))
    return 'replaying ' + module


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        probe = Path(temp)/'ReplayTarget.lean'
        probe.write_text("""import LeanChecker

open Lean

#eval show IO Unit from do
  let some name ← IO.getEnv "PACKAGE_REPLAY_TARGET" | throw <| IO.userError "No target"
  replayFromImports name.toName
  IO.println s!"checked {name}"
""",encoding='utf-8')
        jobs = int(sys.argv[1]) if len(sys.argv)>1 else 2
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for status in pool.map(run, names):
                print(status, flush=True)
