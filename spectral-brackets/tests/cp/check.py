"""Paired checks of the pinned selector and a local boundary correction."""
from build import run
from pathlib import Path
from itertools import product
import argparse, csv, json, math

def cases():
    yield "right",1.,-.006,1.502,.25
    yield "left",3.,-.003,-1.502,.25
    yield "outside",1.,-.006,5.002,.25
    yield "resolved",1.,-.002,1.502,.25
    for w,p,k in product([.10,.25,.45,.55],range(20),range(10)):
        phase=-(p+.5)/2000
        delta=(k+.5)/1000
        yield "right",1.,phase,1.5+delta,w
        yield "left",3.,phase,-1.5-delta,w
        yield "upper",1.,phase,4.995+delta,w

def geometry(base,phase,d,w,guess):
    lower=min(base+phase,guess)-8.
    upper=max(base+phase,guess)+5.
    j=math.floor(((base+d)-lower)/.01)
    middle=lower+(j+.5)*.01
    original=(j>=0 and j<=math.floor((upper-lower)/.01)
              and abs(middle-guess)>=1.5)
    exact=(lower<base+d<upper and abs(base+d-guess)>1.5)
    return int(original and w<.5),int(exact and w<.5)

def parse(lines,size):
    result={}
    for line in lines.splitlines():
        fields=line.split()
        i,j,found,flag,check=map(int,fields[:5])
        x=list(map(float,fields[5:]))
        assert len(x)==7 and all(map(math.isfinite,x))
        assert found==1 and check==1 and flag in (0,1), (i,j,line)
        assert (i,j) not in result
        result[i,j]=(flag,*x)
    assert len(result)==4*size
    return result

def main():
    a=argparse.ArgumentParser()
    a.add_argument("--source",type=Path,help="local CP2K source root at the pinned revision")
    a.add_argument("--examples",action="store_true")
    a.add_argument("--save",type=Path,help="optional directory for numerical results")
    args=a.parse_args()
    dataset=list(cases())
    if args.examples: dataset=dataset[:4]
    raw=run(args.source.resolve() if args.source else None,
            "".join(f"{i} {base} {phase} {d} {w}\n"
                    for i,(_,base,phase,d,w) in enumerate(dataset)))
    results=[parse(raw[k],len(dataset)) for k in ("current","clipped")]
    table=[]
    stats={"inputs":len(dataset),"pairs":4*len(dataset),
           "max_energy_err":0.0,"max_newton_err":0.0,"max_weight_err":0.0,"max_residual":0.0}
    counts={}
    for i,(kind,b,p,d,w) in enumerate(dataset):
        for j in range(4):
            old,g,r,t,z,y,r1,r2=results[0][i,j]
            new,*again=results[1][i,j]
            assert again==[g,r,t,z,y,r1,r2], ("changed a local return",i,j)
            assert (old,new)==geometry(b,p,d,w,g), (i,j,dataset[i],results[0][i,j],new,geometry(b,p,d,w,g))
            for tag,val in [("max_energy_err",max(abs(r-b),abs(t-b-d))),
                            ("max_newton_err",abs(g-b)),
                            ("max_residual",max(abs(r1),abs(r2))),
                            ("max_weight_err",max(abs(z-w),abs(y-(1-w))))]:
                stats[tag]=max(stats[tag],val)
            if i>=4 and j==0:
                rec=counts.setdefault(kind,dict(cases=0,expected=0,missed=0,extra=0))
                rec["cases"]+=1
                rec["expected"]+=new
                rec["missed"]+=int(new and not old)
                rec["extra"]+=int(old and not new)
            if j==0:
                flags=(old,new)
            assert flags==(old,new)
            table.append([i,kind,b,p,d,w,j,g,r,t,z,y,r1,r2,old,new])
            if i<4 and j==3: print(kind,"old -> new",old,new,"roots",r,t,"weights",z,y)
    print(stats,counts)
    assert stats["max_energy_err"]<1e-6
    assert stats["max_newton_err"]<1e-4
    assert stats["max_weight_err"]<5e-5
    assert stats["max_residual"]<1e-5
    if args.save:
        args.save.mkdir(parents=True,exist_ok=True)
        f=args.save
        (f/"window.json").write_text(json.dumps(dict(stats=stats,sweep=counts),indent=2)+"\n",encoding="utf8")
        with (f/"examples.csv").open("w",newline="") as stream:
            c=csv.writer(stream,lineterminator="\n")
            c.writerow("case kind base phase separation w0 fit center root0 root1 Z0 Z1 err0 err1 original clipped".split())
            c.writerows(table[:16])
        if not args.examples:
            with (f/"geometry.csv").open("w",newline="") as stream:
                c=csv.writer(stream,lineterminator="\n")
                c.writerow("case kind base phase separation w0 original clipped".split())
                for row in table[16::4]: c.writerow(row[:6]+row[-2:])

if __name__=="__main__":
    main()
