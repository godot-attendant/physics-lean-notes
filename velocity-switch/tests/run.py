"""Recompute the study tables and compare them, byte for byte in the reference environment."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent
out=base.parent/"results"
env=dict(os.environ,OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",OMP_NUM_THREADS="1")


def hashes():
    return {f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in out.glob("*.csv")}


if __name__=="__main__":
    old=hashes()
    for task in ("rational","repair","clouds","benchmark","catalog"):
        argv=sys.argv[1:] if task in ("clouds","benchmark","catalog") else []
        subprocess.run([sys.executable,"-B","-u",str(base/(task+".py")),*argv],check=True,env=env)
    new=hashes()
    assert len(new)==8
    print("Tables with byte differences (including new files)",
          sorted(key for key in new if old.get(key)!=new[key]))
