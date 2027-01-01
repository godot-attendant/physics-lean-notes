"""Vector figures for the spectral-bracket paper. No plotting packages beyond ReportLab."""
from pathlib import Path
import math
import csv
import sys
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

out=Path(__file__).resolve().parent
ink, muted, sea, rust, rule, light, white=map(HexColor,
    ['#102b40','#47637a','#006b70','#a53a1c','#b4c8ce','#edf5f4','#ffffff'])


def line(x,y,u,v,color=rule,width=.65):
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.line(x,y,u,v)


def label(x,y,t,size=11,color=ink,b=False,align='left'):
    c.setFillColor(color)
    c.setFont('Helvetica-Bold' if b else 'Helvetica',size)
    getattr(c,{'left':'drawString','mid':'drawCentredString','right':'drawRightString'}[align])(x,y,t)


def dot(x,y,color,r=4):
    c.setFillColor(color)
    c.circle(x,y,r,fill=1,stroke=0)


def arrow(x,y,u,v,color):
    line(x,y,u,v,color,1.8)
    angle=math.atan2(v-y,u-x)
    for s in (-.5,.5):
        line(u,v,u-7*math.cos(angle+s),v-7*math.sin(angle+s),color,1.8)



blue=HexColor("#27639b")
gold=HexColor("#ae720b")
redbg=HexColor("#f6e7df")
cloud=HexColor("#dceaf0")
aqua=HexColor("#daedea")
def rect(x,y,w,h,col):
    c.setFillColor(col)
    c.rect(x,y,w,h,stroke=0,fill=1)

def trace(xx,fn,X,Y,col,wd=2,dash=None):
    p=c.beginPath()
    p.moveTo(X(xx[0]),Y(fn(xx[0])))
    for x in xx[1:]:p.lineTo(X(x),Y(fn(x)))
    c.setLineWidth(wd)
    if dash: c.setDash(dash)
    c.setStrokeColor(col)
    c.drawPath(p)
    c.setDash([])

def begin(name,h):
    global c
    c=Canvas(str(out/(name+".pdf")),pagesize=(540,h),invariant=1)
    c.setTitle("Quasiparticle brackets / "+name)
    c.setAuthor("Independent research draft")
def end():
    c.showPage()
    c.save()

def band():
    begin("seam",226)
    label(4,209,"ONE POLE OF THE SELF-ENERGY     /     ENERGY RELATIVE TO THE LOCAL ROOT",11,muted,True)
    X=lambda x: 33+458*x/1.60
    line(X(-.07),160,X(1.71),160,rule,1.1)
    for x,z,name,col in [(0,.25,"local  0.25",blue),(1.502,.75,"rival  0.75",rust)]:
        line(X(x),160,X(x),160+42*z,col,4)
        dot(X(x),160+42*z,col,3.8)
        label(X(x),143,f"{x:.3f}",10,col,True,"mid")
        label(X(x)+(13 if x==0 else -12),160+42*z-3,name,11,col,True,"left" if x==0 else "right")
    pole=X(.3755)
    line(pole,148,pole,192,gold,1.5)
    label(pole+8,183,"pole  0.3755",10.5,gold,True)
    label(530,143,"eV",10,muted,True,"right")
    line(5,130,535,130)
    label(4,112,"JOIN OF THE SEARCH WINDOWS     /     ENLARGED IN meV",11,muted,True)
    xx=lambda x: 13+(x-1485)*16.7
    rect(xx(1485),48,xx(1500)-xx(1485),35,aqua)
    rect(xx(1500),48,xx(1504)-xx(1500),35,redbg)
    rect(xx(1504),48,xx(1515)-xx(1504),35,cloud)
    for a in range(1486,1501,2):line(xx(a),48,xx(a),57,sea,1.2)
    for a in [1494,1504,1514]:line(xx(a),77,xx(a),92,blue,1.5)
    line(xx(1494),91,xx(1504),91,blue,1.5)
    dot(xx(1499),91,blue,3.5)
    line(xx(1502),40,xx(1502),82,rust,2.4)
    dot(xx(1502),73,rust,4)
    label(xx(1492),64,"fine search",11,sea,True,"mid")
    label(xx(1510),62,"next coarse cell",11,blue,True,"mid")
    for a in (1494,1500,1504,1514):label(xx(a),32,str(a),10,muted,False,"mid")
    label(xx(1502),13,"1502  rival",10.5,rust,True,"mid")
    label(xx(1493),89,"skipped cell",10,blue,True,"right")
    label(xx(1505),89,"midpoint 1499",10,blue,False)
    end()

def curves(name,entries,xt,yt):
    begin(name,234)
    X=lambda x:42+472*x
    Y=lambda x:36+157*x
    for i in range(6):
        x=i/5
        line(X(0),Y(x),X(1),Y(x),rule,.42)
        label(34,Y(x)-3,f"{x:.1f}",10,muted,False,"right")
        label(X(x),Y(0)-15,f"{x:.1f}",10,muted,False,"mid")
    line(X(0),Y(0),X(1),Y(0),muted,.8)
    line(X(0),Y(0),X(0),Y(1),muted,.8)
    label(2,218,yt,11,muted,True)
    label(278,3,xt,11,muted,True,"mid")
    xx=[k/1000 for k in range(1001)]
    for j,(title,col,fn,dash) in enumerate(entries):
        x=55+j*124
        line(x,206,x+22,206,col,2)
        label(x+29,202,title,10.5,col,True)
        trace(xx,fn,X,Y,col,2,dash)
    end()

def phase():
    def prob(w):
        return lambda h: max(0,min(h,w,2*math.sqrt(w)-h))/h if h else 1.
    curves("phase",[(f"w = {w:.2f}",col,prob(w),dash) for w,col,dash in
        [(.64,blue,None),(.25,sea,[6,2]),(.09,gold,None),(.04,rust,[4,2])]],
        "Mesh width / symmetric gap","WORST PROBABILITY OF A CLEAR BRACKET")

def window():
    def upper(r):return lambda z:(z+math.sqrt(z*z+4*(1-z)*r*r))/2
    curves("inverse",[("w = z",muted,lambda z:z,[4,3])]+
        [(f"t/g = {r:.2f}",col,upper(r),None) for r,col in [(.08,sea),(.25,blue),(.50,rust)]],
        "Finite-difference weight z","UPPER LIMIT ON THE TRUE RESIDUE w")

def sweep():
    data=list(csv.DictReader((out.parent/"results"/"geometry.csv").open(newline="")))
    begin("sweep",212)
    label(4,196,"GRID PHASE AND RIVAL POSITION     /     SYNTHETIC SCALAR FITS",11,muted,True)
    for j,(name,title) in enumerate([("right","Right join"),("left","Left join"),("upper","Upper cap")]):
        x=24+178*j
        label(x+68,172,title,12,ink,True,"mid")
        a=[r for r in data if r["kind"]==name and float(r["w0"])==.25]
        assert len(a)==200
        for r in a:
            p=-float(r["phase"])*1000
            ofs=(abs(float(r["separation"]))-(1.50 if j<2 else 5))*1000
            col={(0,1):rust,(1,0):gold,(1,1):aqua,(0,0):cloud}[int(r["original"]),int(r["clipped"])]
            rect(x+(p-.25)*13.6,62+(ofs+(-.5 if j<2 else 4.5))*9.6,6.65,9.4,col)
        for p in (0,5,10):
            label(x+p*13.6,48,str(p),9.5,muted,False,"mid")
        for p in (0,5,10):
            label(x-4,59+p*9.6,str(p if j<2 else p-5),9,muted,False,"right")
    label(270,30,"Minus the initial offset in meV  /  vertical axis gives distance past the nominal edge in meV",
          10,muted,False,"mid")
    for j,(name,col) in enumerate([("missed flag",rust),("extra flag",gold),("both flag",aqua),("both clear",cloud)]):
        rect(24+j*133,5,13,12,col)
        label(44+j*133,7,name,10.5,ink,True)
    end()

if __name__=="__main__":
    band()
    phase()
    window()
    sweep()
