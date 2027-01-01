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
        label(X(0)-8,Y(v)-3,f"{v:.3g}",10,muted,False,"right")
    for v in xt:
        label(X(v),Y(ym)-14,f"{v:g}",10,muted,False,"mid")



c=doc("corners",184)
for center,k in [(122,1),(387,2)]:
    g=math.sqrt(1/3 if k==1 else 3/5)
    X=lambda t: center+68*t
    Y=lambda t: 86+68*t
    label(center,171,"Linear in each variable" if k==1 else "Quadratic in each variable",12,ink,True,"mid")
    box(X(-1),Y(-1),136,136,light,muted,r=0)
    vals=[-g,g] if k==1 else [-g,0,g]
    L=[-1,1] if k==1 else [-1,0,1]
    for t in vals:
        line(X(t),Y(-1),X(t),Y(1),rule)
        line(X(-1),Y(t),X(1),Y(t),rule)
    for t in vals:
        for u in L:
            dot(X(t),Y(u),sea,3.4)
            dot(X(u),Y(t),sea,3.4)
    for i in [-1,1]:
        for j in [-1,1]:
            dot(X(i),Y(j),rust,4)
            dot(X(i),Y(j),white,2.5)
    label(center,3,"8 tests" if k==1 else "18 tests, 17 locations",10,muted,False,"mid")
close()

c=doc("pair",168)
X=lambda t: 38+458*t
Y=lambda v: 33+45*(v-1)
label(38,153,"Two one-dimensional interpolation factors and their product",11,ink,True)
ticks(X,Y,1,[1,1.5,2,7/3])
g=math.sqrt(.6)
def env(t):
    return 1+t-t*t if t<=1 else 2*t*t-1
for fun,co in [(lambda t: env(t),blue),(lambda t: env(t/g),sea),(lambda t: env(t/g)*env(t),rust)]:
    path([(X(i/500),Y(fun(i/500))) for i in range(501)],co,1.9)
key(42,127,"Lobatto",blue)
key(140,127,"Gauss",sea)
key(232,127,"Product",rust)
label(270,3,"Absolute reference coordinate",10,muted,False,"mid")
close()

c=doc("bubble",172)
X=lambda t: 38+454*t
Y=lambda v: 34+86*v
label(38,156,"All corner and mixed tests pass",11,ink,True)
ticks(X,Y,0,[0,.5,1])
path([(X(0),Y(1.1)),(X(1),Y(1.1))],rust,1.0,[3,3])
label(477,Y(1.1)+5,"Tolerance  1.1",10,rust,True,"right")
f=lambda t: 1+2*t*(g-t)/(1+g)
path([(X(i/500),Y((1+f(i/500)**2)/2)) for i in range(501)],sea,2.2)
dot(X(g/2),Y((1+f(g/2)**2)/2),rust,3.5)
label(X(g/2),Y((1+f(g/2)**2)/2)+8,"1.18334",10,rust,True,"mid")
label(265,2,"Positive half of the diagonal",10,muted,False,"mid")
close()
