"""Compile isolated CP2K source in an empty temporary build directory."""
from pathlib import Path
import argparse, hashlib, os, subprocess, tempfile, urllib.request, sys

HERE=Path(__file__).resolve().parent
PIN="bdec97139b70671225d02575614feeaa9cce1e11"
FILES={
  "src/base/kinds.F": "509bf418e94a8a0194bc1f95cdb960f3b355d937d069aaeccde532b9f0ff6eaf",
  "src/common/physcon.F": "b6786074b78f1b086d5267574da9ee27cf45852915fc7a26fefc1a6982e5112a",
  "src/common/double_double.F": "db003e4c35f61aab86b8a6f9b2771e2e799f63ca1d6e53795d21494336541b07",
  "src/bandstructure/gw_utils_nevanlinna.F": "8d30091f77f465a3fb599e581f2dc8ce015f4d2c7498c96ac34e685d0e23f172",
  "src/rpa_gw.F": "b82a26b6b9115dbeb648e86c64fd50298a130ef2fbcbf03ad5fa9d8d99cd121a",
  "src/bandstructure/gw_utils.F": "80beda60fa2c0b4b284c7b70a860e6f7b07eec69ffd98a62dc944e770627d2b9"
}

def put(f,body):
    Path(f).parent.mkdir(parents=True,exist_ok=True)
    Path(f).write_text(body,encoding="utf-8",newline="\n")

def prepare(cache):
    for f,digest in FILES.items():
        if cache is None:
            with urllib.request.urlopen("https://raw.githubusercontent.com/cp2k/cp2k/"+PIN+"/"+f,timeout=60) as stream:
                data=stream.read()
        else:
            data=(cache/f).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("Source hash mismatch in "+f)
        put(f,data.decode("utf8"))
    put("src/base/base_uses.f90","    USE stopwatches, ONLY: timeset, timestop\n")
    lines=Path("src/rpa_gw.F").read_text(encoding="utf8").splitlines(keepends=True)
    def part(start,end):
        return "".join(lines[start-1:end])
    original=part(4357,4552)+part(4634,4700)+part(4726,4937)
    revised=original.replace(part(4925,4932),(HERE/"clip.inc").read_text(encoding="utf8"))
    revised=revised.replace(part(4915,4915),part(4915,4915).rstrip()+", xlo, xhi, flo, fhi\n")
    assert revised != original and "xlo = wide_e(k)" in revised
    for k,body in [("current",original),("clipped",revised)]:
        put(k+".f90",(HERE/"header.inc").read_text(encoding="utf8")+body+"\nend module\n")

def run(cache,driver_input):
    old=Path.cwd()
    fc=os.getenv("FC","gfortran")
    flags=["-O2","-fno-fast-math","-ffp-contract=off","-ffree-form",
           "-ffree-line-length-none","-fcheck=bounds","-cpp"]
    print(subprocess.check_output([fc,"--version"],text=True).splitlines()[0])
    with tempfile.TemporaryDirectory(dir=old) as tmp:
        os.chdir(tmp)
        env=dict(os.environ,TEMP=tmp,TMP=tmp,TMPDIR=tmp)
        try:
            prepare(cache)
            subprocess.run([fc,*flags,"-c","src/base/kinds.F",str(HERE/"support.f90"),
               "src/common/physcon.F","src/common/double_double.F",
               "src/bandstructure/gw_utils_nevanlinna.F"],check=True,env=env)
            objects=sorted(str(p) for p in Path(".").glob("*.o"))
            out={}
            for k in ["current","clipped"]:
                exe=Path.cwd()/(k+".exe")
                subprocess.run([fc,*flags,k+".f90",str(HERE/"fit.f90"),*objects,
                                "-o",str(exe)],check=True,env=env)
                out[k]=subprocess.check_output([str(exe)],input=driver_input,text=True)
            return out
        finally:
            os.chdir(old)
