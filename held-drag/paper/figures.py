"""Generate vector plots from the measurements and the closed formulas."""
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


sys.path.insert(0,str(out.parent/'tests'))
from law import schedule

blue=HexColor('#27639b')
amber=HexColor('#b67a1f')
cloud=HexColor('#e4eef2')

def trace(points,color,width=1.9,dash=()):
    if dash:
        c.setDash(dash)
    c.setLineCap(1)
    c.setLineJoin(1)
    p=c.beginPath()
    p.moveTo(*points[0])
    for point in points[1:]:
        p.lineTo(*point)
    c.setLineWidth(width)
    c.setStrokeColor(color)
    c.drawPath(p)
    c.setDash()

def save():
    c.showPage()
    c.save()

def key(x,y,text,color,dash=()):
    trace([(x,y),(x+24,y)],color,2.1,dash)
    label(x+31,y-3.6,text,11,color,True)

c=Canvas(str(out/'feedback.pdf'),pagesize=(570,244),invariant=1)
c.setTitle('Growth and decay under the same rotating resistance')
with (out.parent/'tests'/'orbits.csv').open(encoding='utf8') as f:
    rows=list(csv.DictReader(f))
def series(m):
    return [(int(t['k']),float(t['squared'])) for t in rows if t['mode']==m and t['n']=='1']
def X(k):return 39+k*515/32
def Y(q):return 33+17.1*(5.4+math.log10(q))
label(0,229,'Squared slip at the incoming half step',14,ink,True)
label(566,229,'Logarithmic scale',11,muted,False,'right')
for i in range(-5,5,2):
    y=Y(10**i)
    line(39,y,554,y,cloud,.8)
    label(31,y-3.6,'1e'+str(i),10,muted,False,'right')
for k in range(0,33,4):
    line(X(k),29,X(k),32,muted,.7)
    label(X(k),16,str(k),10.5,muted,False,'mid')
line(39,32,554,32,rule,.75)
styles=[('warm','Matched start',amber,(4,3)),('cold','Empty cache',rust,()),
        ('fixed','Fixed axes',blue,(2,2)),('reconstruct','Half-step slip',sea,())]
for x0,(m,t,col,dash) in zip((39,175,307,418),styles):
    key(x0,209,t,col,dash)
    trace([(X(k),Y(q)) for k,q in series(m)],col,1.9,dash)
    for k,q in series(m):
        if k%8==0 and k>0: dot(X(k),Y(q),col,2.7)
label(295,1,'Completed exchanges',10.5,muted,False,'mid')
save()

c=Canvas(str(out/'clock.pdf'),pagesize=(570,210),invariant=1)
c.setTitle('One block, two sampling clocks')
label(1,192,'Between runs',13.5,ink,True)
label(129,192,'The first drift still uses the previous load.',11.5,muted)
label(1,86,'At the force stage',13.5,ink,True)
label(147,86,'The sampled velocity already includes the incoming half kick.',11.5,muted)
for base in (139,37):
    line(44,base,549,base,rule,1.2)
    for k in range(7):
        x=50+k*82
        if k%2==0:
            line(x,base-6,x,base+6,ink,1.2)
            label(x,base-19,'t'+str(k//2),11,muted,True,'mid')
        else:
            dot(x,base,ink,3.5)
            label(x,base-19,'drift',10.5,muted,False,'mid')
        if k<6:
            old = k==0
            col=rust if old else sea
            text='previous' if old else 'current'
            line(x+7,base+9,x+75,base+9,col,2)
            label(x+41,base+16,text,10,col,True,'mid')
arrow(50,177,50,151,rust)
arrow(214,76,214,49,sea)
label(52,109,'Read v at t0',10.3,rust,True,'mid')
label(214,1,'Read w before the second kick at t1',10.3,sea,True,'mid')
save()

def limit(n,gamma):
    r=5/11
    if gamma==0:return 2*n/(n+2*r)
    lo=0.
    hi=min(n/r,2*n/(n-2*r))
    # Test the lower gain gamma*beta together with the upper gain beta.
    for _ in range(70):
        q=(lo+hi)/2
        a=(1+1/gamma)*n/(2*q)
        b=(1/gamma-1)*n/(2*q)
        w=max(n/4,math.sqrt(a*r))
        if (a+r-2*w)*(a+r+2*w-n)>b*b:lo=q
        else:hi=q
    return (lo+hi)/2

c=Canvas(str(out/'boundary.pdf'),pagesize=(570,238),invariant=1)
c.setTitle('Upper gain at the sharp stability boundary')
label(1,221,'Critical block gain',14,ink,True)
label(568,221,'Fluid mass / body mass = 10',11,muted,False,'right')
def X(g):return 36+518*g
def Y(q):return 38+(q-.9)*54
for i in [1,1.5,2,2.5,3,3.5]:
    line(36,Y(i),554,Y(i),cloud,.75)
    label(27,Y(i)-3.6,f'{i:g}',10.3,muted,False,'right')
for i in range(6):
    g=i/5
    line(X(g),34,X(g),37,muted)
    label(X(g),20,f'{g:g}',10.5,muted,False,'mid')
line(36,37,554,37)
line(36,37,36,Y(3.8))
label(297,2,'Weak / strong principal gain',11,muted,False,'mid')
for n,col,dsh,loc in [(1,sea,(),36),(2,blue,(5,2.5),152),(8,amber,(1,3),268)]:
    key(loc,202,'N = '+str(n),col,dsh)
    trace([(X(i/600),Y(limit(n,i/600))) for i in range(601)],col,2.15,dsh)
key(384,202,'Fresh sampling',muted,(8,4))
trace([(36,Y(2)),(554,Y(2))],muted,1.15,(8,4))
xx,yy=X(7/44),Y(55/28)
dot(xx,yy,rust,3.85)
line(xx-2,yy+4,xx-32,yy+56,rust,1.)
label(xx-61,yy+60,'Test case',10.6,rust,True)
save()

c=Canvas(str(out/'adjustment.pdf'),pagesize=(570,210),invariant=1)
c.setTitle('Minimum peak correction with a clean outgoing cache')
label(1,192,'A    Eight-step correction',13.2,ink,True)
label(295,192,'B    Peak versus block length',13.2,ink,True)
label(1,174,'Fraction of old minus target increment',10.5,muted)
label(295,174,'Minimum absolute cap on that fraction',10.5,muted)
_,_,arr=schedule(8)
for v,tag in [(-5/26,'-5/26'),(0,'0'),(5/26,'5/26')]:
    u=97+v*272
    line(34,u,269,u,rule if v==0 else cloud)
    label(28,u-3.6,tag,9.5,muted,False,'right')
for i,v in enumerate(arr):
    x=49+i*29.1
    color=amber if i==4 else (rust if v<0 else sea)
    if v!=0:
        c.setFillColor(color)
        c.rect(x-8,min(97,97+float(v)*272),16,abs(float(v))*272,stroke=0,fill=1)
    else: dot(x,97,sea,2.9)
    label(x,22,str(i+1),10.5,muted,False,'mid')
label(151,3,'Force evaluation',10.4,muted,False,'mid')
def PX(n):return 327+226*(n-3)/29
def PY(v):return 36+113*float(v)
for v in [0,.25,.5,.75,1]:
    line(327,PY(v),553,PY(v),cloud)
    label(318,PY(v)-3.5,f'{v:g}',10,muted,False,'right')
trace([(PX(n),PY(schedule(n)[1])) for n in range(3,33)],sea,1.7)
for n in range(3,33):
    dot(PX(n),PY(schedule(n)[1]),amber if n==8 else sea,3 if n==8 else 1.7)
for n in [3,8,16,24,32]:
    label(PX(n),22,str(n),10.5,muted,False,'mid')
line(PX(8)+3,PY(schedule(8)[1])+3,420,109,amber)
label(425,106,'5/26 at N = 8',10.7,amber,True)
label(440,3,'Substeps per exchange',10.4,muted,False,'mid')
save()
