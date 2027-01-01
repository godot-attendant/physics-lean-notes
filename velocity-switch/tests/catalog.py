"""Full pairwise catalog audit. Use one BLAS thread for reproducibility."""
import csv
from pathlib import Path
import sys

import numpy as np
from scipy.special import spherical_jn

from upstream import cosines, flip_matrix, positions, routines, spectrum, weights

RESULTS = Path(__file__).resolve().parents[1]/"results"


def partials(r,mu,k,w):
    """Accumulate two Gram sums in five chunks. Do not store a 3-D covariance."""
    assert np.all(k>0) and np.all(r>0) and np.max(r)*np.max(k)<120
    short=np.zeros_like(mu)
    long=np.zeros_like(mu)
    mono=np.zeros_like(mu)
    worst=0.
    for idx in np.array_split(np.arange(len(k)),5):
        X=np.outer(r,k[idx])
        W=w[idx]
        # Continued fractions, backward tail set to zero at 310.
        ratio=0.
        rr={}
        for l in range(309,0,-1):
            ratio=X/(2*l+3-X*ratio)
            if l<200:
                rr[l]=ratio
        last=spherical_jn(0,X)
        here=spherical_jn(1,X)
        mono+=(here*W)@here.T
        p0=np.ones_like(mu)
        p1=mu
        for l in range(1,201):
            d=last-(l+1)*here/X
            if l in (1,2,10,20,21,30,50,70,90,110,119,140,170,200):
                sel=X[::23,::9]
                worst=max(worst,np.max(abs(d[::23,::9]-spherical_jn(l,sel,derivative=True))))
            out=(2*l+1)*p1*((d*W)@d.T)
            long+=out
            if l<=20:
                short+=out
            if l<200:
                last,here=here,here*rr.pop(l)
                p0,p1=p1,((2*l+1)*mu*p1-l*p0)/(l+1)
    assert worst<2e-10,worst
    return [0.5*(M+M.T) for M in (short,long,mono)],worst


def main(cache):
    coords=positions(cache)
    ra,dec,r=coords
    mu=cosines(ra,dec)
    n=len(r)
    assert n==518
    pairs=np.triu_indices(n,1)
    print(n, r.min(),r.max(),np.min(abs(mu[pairs]-.95)),flush=True)
    ref=routines(cache)
    rows=[]
    for kind in ("tt","mm"):
        k,p,fs8=spectrum(kind,cache)
        w=weights(k,p,fs8)
        (B,A,M),err=partials(r,mu,k,w)
        print(kind,"derivative sample error",err,flush=True)
        exact=flip_matrix(ref,coords,k,p,fs8)-M
        dev=abs(A-exact).max()/np.diag(exact).max()
        assert dev<5e-10,dev
        C=np.where(mu>=.95,A,B)
        # Remove a fitted monopole and three dipole components in the same metric.
        X=np.c_[np.ones(n),np.cos(ra)*np.cos(dec),np.sin(ra)*np.cos(dec),np.sin(dec)]
        Z=np.linalg.qr(X,mode="complete")[0][:,4:]
        for mode,D in (("full",exact),("200",A),("20",B),("switch",C)):
            val=np.linalg.eigvalsh(D)
            residual=np.linalg.eigvalsh(Z.T@D@Z)
            delta=D-exact
            e=np.linalg.eigvalsh(delta)
            norm=abs(e).max()
            row=[kind,mode,n,int((mu[pairs]<.95).sum()),int((val<0).sum()),
                 *[f"{v:.9g}" for v in (val[0],residual[0],np.diag(D).mean(),
                 abs(delta).max(),np.sqrt(np.mean(delta[pairs]**2)),norm)]]
            print(*row,flush=True)
            rows.append(row)
            if mode=="switch":
                assert np.all(D[mu>=.95]==A[mu>=.95])
                assert np.all(D[mu<.95]==B[mu<.95])
    RESULTS.mkdir(exist_ok=True)
    with (RESULTS/"catalog.csv").open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["power","kernel","n","below_cut_pairs","negative",
                         "min_eigen","min_projected","mean_diagonal","max_entry_error",
                         "rms_offdiag_error","spectral_error"])
        writer.writerows(rows)


if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else None)
