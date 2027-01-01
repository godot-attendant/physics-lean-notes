"""Fetch and verify the numerical reference material in a pinned FLIP revision."""
import ast
import hashlib
import io
import urllib.request
from pathlib import Path

import numpy as np
from scipy.special import spherical_jn

REV = "d86e8782c1800d1b17cd86ae6e4220c9362c7750"
GEN = "flip/covariance/analytical/carreres23/generator.py"
INDEX = "flip/covariance/cov_utils.py"
COEFF = "flip/covariance/analytical/carreres23/coefficients.py"
CAT = "flip/data/data_velocity.parquet"
DIGESTS = {
    GEN: "b05401a82023fb3bc5c9da02ae2435add5ceb6ce9aee199a8add2a34dbe5b304",
    INDEX: "359f329c79d85b3aa12c3a8822f4b5351c6886a4ba9817e207f76b57e3b169d2",
    COEFF: "bb0f7a87108b0eb6bfd2a2c5a4a1c84ce45bd7965c1d00135fcae9c441d7a66d",
    CAT: "9b95a42f72d1cf01ca97e020c4c567867ffc21a0797b1b66d458a9a377ca4757",
    "flip/data/power_spectrum_tt.txt": "5acddbf17b73649d1a34a4fb8373d16f4350583b6fa4505353a9c28b41b96577",
    "flip/data/power_spectrum_mm.txt": "4e5b5a33c8314e7c9447778b3351877fa1c272d440d45e9c1e6ba18d16248fc3",
}


def fetch(path,cache=None):
    if cache is not None:
        data = (Path(cache)/path).read_bytes()
    else:
        url=f"https://raw.githubusercontent.com/corentinravoux/flip/{REV}/{path}"
        with urllib.request.urlopen(url,timeout=60) as f:
            data=f.read()
    if path!=CAT:
        data=data.replace(b"\r\n",b"\n")
    if hashlib.sha256(data).hexdigest()!=DIGESTS[path]:
        raise ValueError(f"unexpected content for {path}")
    return data


def spectrum(kind,cache=None):
    raw=fetch(f"flip/data/power_spectrum_{kind}.txt",cache)
    fs8=float(raw.splitlines()[0].split(b"=")[1].split(b"&")[0])
    k,p=np.loadtxt(io.BytesIO(raw))
    assert np.all(p>0) and np.all(np.diff(k)>0)
    return k,p,fs8


def positions(cache=None):
    import tempfile
    import duckdb
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"angles.parquet"
        path.write_bytes(fetch(CAT,cache))
        table=duckdb.read_parquet(str(path))
        data=table.select("ra,dec,rcom_zobs").fetchnumpy()
    return tuple(data[key] for key in ("ra","dec","rcom_zobs"))


def routines(cache=None):
    # Execute only the reviewed function bodies, without installing a plugin.
    ns={"np":np, "spherical_jn":spherical_jn}
    targets={GEN: {"angle_between","separation","window","intp","compute_coef"},
             INDEX: {"compute_i_j"},
             COEFF: {"get_coefficients","get_diagonal_coefficients"}}
    for path,names in targets.items():
        tree=ast.parse(fetch(path,cache))
        nodes=[fn for fn in tree.body if isinstance(fn,ast.FunctionDef) and fn.name in names]
        assert {fn.name for fn in nodes}==names
        exec(compile(ast.Module(body=nodes,type_ignores=[]),path,"exec"),ns)
    return ns


def flip_matrix(routines,coords,k,p,fs8,batch=512):
    ra,dec,r=coords
    n=len(r)
    C=np.eye(n)*np.trapezoid(p/3,k)
    z=n*(n-1)//2
    for start in range(0,z,batch):
        i,j=routines["compute_i_j"](n,np.arange(start,min(start+batch,z)))
        X=[ra[i],ra[j],dec[i],dec[j],r[i],r[j]]
        C[i,j]=C[j,i]=routines["compute_coef"](k,p,X)
    coeff,=routines["get_coefficients"]({"fs8":fs8},"velocity")["vv"]
    C*=100**2/(2*np.pi**2)*coeff
    return C


def weights(k,p,fs8):
    dk=np.diff(k)
    w=.5*(np.r_[0,dk]+np.r_[dk,0])
    return p*w*(100*fs8)**2/(2*np.pi**2)


def cosines(ra,dec):
    n=np.c_[np.cos(ra)*np.cos(dec),np.sin(ra)*np.cos(dec),np.sin(dec)]
    X=np.clip(n@n.T,-1.,1.)
    np.fill_diagonal(X,1.)
    return X
