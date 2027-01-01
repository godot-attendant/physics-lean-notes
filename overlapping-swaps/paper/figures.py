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


def path(data,color=sea,width=1.7,dash=None):
    c.saveState()
    c.setStrokeColor(color)
    c.setLineWidth(width)
    if dash:
        c.setDash(dash)
    c.setLineJoin(1)
    p=c.beginPath()
    for i,(x,y) in enumerate(data):
        (p.lineTo if i else p.moveTo)(x,y)
    c.drawPath(p)
    c.restoreState()


def polygon(data,color):
    c.setFillColor(color)
    p=c.beginPath()
    for i,(x,y) in enumerate(data):
        (p.lineTo if i else p.moveTo)(x,y)
    p.close()
    c.drawPath(p,fill=1,stroke=0)


def doc(name,h):
    canvas=Canvas(str(out/(name+".pdf")),pagesize=(520,h),invariant=1,pageCompression=1)
    canvas.setTitle(name.replace("-"," ").title())
    return canvas



blue=HexColor("#1f5183")
pale=HexColor("#d9e8ec")
orange=HexColor("#f7e6d8")
dark=HexColor("#142f3f")


def close():
    c.showPage()
    c.save()


def box(x,y,w,h,bg=light,stroke=None,r=5):
    c.setFillColor(bg)
    c.setStrokeColor(stroke or bg)
    c.setLineWidth(.9)
    c.roundRect(x,y,w,h,r,stroke=bool(stroke),fill=1)


def key(x,y,t,co,sz=10):
    line(x,y+3,x+14,y+3,co,2.4)
    label(x+20,y,t,sz,co,True)


def ticks(X,Y,ym,yt,xt=(0,.25,.5,.75,1.),linewidth=1):
    for v in yt:
        line(X(0),Y(v),X(1),Y(v),rule if v==0 else pale,linewidth*.65)
        label(X(0)-8,Y(v)-3,f"{v:g}",10,muted,False,"right")
    for v in xt:
        label(X(v),Y(ym)-14,f"{v:g}",10,muted,False,"mid")


c=doc("frontier",195)
label(36,180,"Largest equal attempt probability",12,ink,True)
label(290,180,"Joint queries at the reversible limit",12,ink,True)
X=lambda r: 36+197*r
Y=lambda p: 44+222*(p-.5)
base=[i/300 for i in range(301)]
ticks(X,Y,.5,[.5,.6,.7,.8,.9,1.])
polygon([(X(r),Y((1+r)/2)) for r in base]+[(X(r),Y(1/(2-r))) for r in base[::-1]],light)
path([(X(r),Y((1+r)/2)) for r in base],blue,2)
path([(X(r),Y(1/(2-r))) for r in base],sea,2)
line(X(0),Y(.5),X(1),Y(.5),rust,1.7)
dot(X(1),Y(.5),rust,3.6)
dot(X(1),Y(.5),white,2.1)
dot(X(1),Y(1.),rust,3.0)
key(36,7,"Stationary",blue,9)
key(108,7,"Reversible",sea,9)
key(183,7,"Local",rust,9)
X=lambda r: 290+212*r
Y=lambda y: 44+285*y
ticks(X,Y,0,[0,.1,.2,.3,.4])
Q=lambda r: 2*r*(1-r)/(2-r)
path([(X(r),Y(Q(r))) for r in base],sea,2.25)
r=2-math.sqrt(2)
dot(X(r),Y(Q(r)),rust,3.4)
label(X(r),Y(Q(r))+8,"34.31%",10,rust,True,"mid")
label(396,7,"Overlap parameter  r",10,muted,False,"mid")
label(242,30,"r",10,muted,True)
close()


c=doc("corners",170)
points=[(50,131),(185,131),(50,36),(185,36)]
for i,j in [(0,1),(0,2),(1,3),(2,3)]:
    line(*points[i],*points[j],sea if i==0 else rule,2)
path([points[0],points[3]],rust,1.35,[4,3])
for i,(x,y) in enumerate(points):
    co=ink if not i else sea if i!=3 else rust
    dot(x,y,co,15)
    label(x,y-4,["A","B","C","D"][i],13,white,True,"mid")
    label(x+(-25 if i%2==0 else 25),y-4,["00","10","01","11"][i],10,co,True,"mid")
label(117,140,"first",11,sea,True,"mid")
label(43,81,"second",10,sea,True,"right")
label(193,81,"second",10,muted)
label(117,45,"first",11,muted,True,"mid")
line(252,11,252,157)
for i,(title,txt,co) in enumerate([
    ("Current mass","a is known before either trial.",ink),
    ("Two read-only evaluations","The separate swaps give b and c.",sea),
    ("Missing completion","Only a joint trial directly gives d.",rust)]):
    y=137-52*i
    label(274,y,title,12,co,True)
    label(274,y-16,txt,11,ink)
close()


c=doc("shift",171)
label(12,154,"Layer n",11,ink,True)
label(218,154,"Layer n + 1",11,ink,True)
label(508,154,"One fixed i",10,muted,False,"right")
# The same j column is conserved after shifting the C and D rows.
for j in range(5):
    x=51+88*j
    label(x,126,f"j = {j}",10,muted,False,"mid")
    for y,title,co in [(96,"B",blue),(51,"C",rust)]:
        k=j if title=="B" else j-1
        if k<0:
            box(x-34,y-10,68,21,orange)
            label(x,y-3,"extra",10,rust,True,"mid")
        else:
            box(x-34,y-10,68,21,light)
            label(x,y-3,f"{title}({k})",11,co,True,"mid")
    arrow(x,83,x,65,rule)
    label(x,17,"A + D",11,sea,True,"mid")
    arrow(x,40,x,29,sea)
box(451,41,63,21,orange)
label(482,48,"C(4)",11,rust,True,"mid")
label(482,26,"lost edge",9,rust,True,"mid")
arrow(68,157,208,157,rule)
close()


c=doc("screen",159)
label(14,140,"One uniform variate",11,ink,True)
label(507,140,"Example   p = q = 2/3,  r = 1/2",10,muted,False,"right")
# Visible (1,1,1/2) at the tight two-square obstruction, u=2/3 and v=1/3.
# l=1/6, h=1/3; shared masses (1/6,1/3,0,1/6); remaining 1/3.
xs=[15,96,258,339,501]
for i,txt in enumerate(["Hold","First only","Both","Query"]):
    x,y=xs[i],xs[i+1]
    box(x,92,y-x-2,28,[light,pale,light,orange][i],r=2)
    label((x+y)/2,102,txt,11,[ink,ink,ink,rust][i],True,"mid")
for x,t in zip(xs,["0","1/6","1/2","2/3","1"]):
    label(x,79,t,10,muted,False,"mid")
label(15,51,"Residual if d = 1/4",11,ink,True)
label(15,20,"Residual if d = 1",11,ink,True)
for i,(a,b) in enumerate([("First","Second"),("Hold","Both")]):
    y=44-31*i
    line(153,y+10,329,y+10)
    for j,txt in enumerate([a,b]):
        box(339+j*81,y,79,22,orange,r=2)
        label(378+j*81,y+7,txt,10,rust,True,"mid")
close()


c=doc("window",185)
label(35,168,"Width before the factor 2 times the common coefficient",11,ink,True)
X=lambda r: 35+460*r
Y=lambda q: 32+117*q
ticks(X,Y,0,[0,.25,.5,.75,1.])
w=lambda r: 1-r if r<=.5 else 1/(4*r) if 2*r*r<=1 else r*(1-r*r)
for v in [.5,math.sqrt(.5)]:
    path([(X(v),Y(0)),(X(v),Y(1))],rule,.75,[3,3])
for left,right,co in [(0,.5,blue),(.5,math.sqrt(.5),rust),(math.sqrt(.5),1,sea)]:
    rs=[left+(right-left)*i/200 for i in range(201)]
    path([(X(r),Y(w(r))) for r in rs],co,2.4)
label(125,137,"Flat star",11,blue,True)
label(283,113,"Interior",11,rust,True)
label(395,86,"Matched star",11,sea,True)
label(505,18,"r",11,muted,True)
close()


c=doc("overlap",147)
label(10,131,"Two disjoint swaps",11,ink,True)
label(508,131,"Distances in angstroms",10,muted,False,"right")
X=lambda r: 260+15*r
for a,b,co in [(-5,0,blue),(4,0,sea)]:
    p=X(a)
    box(p-90,51 if a>0 else 61,180,22,light if a>0 else pale,r=3)
line(20,67,500,67,rule,1.1)
for i,v in enumerate([-15,-5,0,4,15]):
    x=X(v)
    shade=[blue,blue,rust,sea,sea][i]
    dot(x,67,shade,12.5)
    label(x,63,["B","A","X","A","B"][i],12,white,True,"mid")
    label(x,34,str(v),11,shade,True,"mid")
for a,b,name,col in [(-15,-5,"Second swap",blue),(4,15,"First swap",sea)]:
    arrow(X(a)+5,97,X(b)-5,97,col)
    arrow(X(b)-5,97,X(a)+5,97,col)
    label((X(a)+X(b))/2,106,name,11,col,True,"mid")
label(260,10,"shared site",10,rust,True,"mid")
close()


c=doc("alloy",203)
with (out.parent/"checks"/"fcc.csv").open(encoding="ascii") as f:
    rows=list(csv.DictReader(f))
X=lambda x: 46+6.9*x
Y=lambda y: 107+0.8*y
label(45,188,"Mixed energy in microelectronvolts",11,ink,True)
label(489,188,"128 frozen alloy squares",10,muted,False,"right")
for y in [-80,-40,0,40,80]:
    line(X(0),Y(y),X(64),Y(y),rule if y==0 else pale,1 if y==0 else .65)
    label(36,Y(y)-3,str(y),10,muted,False,"right")
for x in range(0,65,8):
    label(X(x),23,str(x),10,muted,False,"mid")
for row in rows:
    x=int(row["shared"])
    y=float(row["delta_eV"])*1e6
    dot(X(x),Y(y),sea if y>0 else rust,2.25)
label(266,5,"Number of atoms in both density neighborhoods",10,muted,False,"mid")
close()


c=doc("three-body",176)
X=lambda x: 42+448*x
Y=lambda x: 88+298*x
label(41,161,"Odd-flip imbalance",11,ink,True)
label(488,161,"Three proposals, full attempt probability",10,muted,False,"right")
ticks(X,Y,-.2,[-.2,-.1,0,.1,.2])
for start,end,col in [(0,.5,rust),(.5,1.,sea)]:
    ts=[start+t*(end-start)/200 for t in range(201)]
    path([(X(t),Y(2*t*(1-t)*(1-2*t))) for t in ts],col,2.25)
dot(X(.5),Y(0),ink,3.5)
label(X(.2),Y(.075),"Heating",11,rust,True,"mid")
label(X(.8),Y(-.085),"Cooling",11,sea,True,"mid")
label(X(.5)+11,Y(0)+7,"Stationary",10,muted,True)
label(502,14,"t",11,muted,True)
close()
