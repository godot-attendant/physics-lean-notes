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



def page(name,h):
    global c
    c=Canvas(str(out/(name+'.pdf')),pagesize=(500,h),invariant=1)
    c.setTitle(name)
    c.setLineJoin(1)
    c.setLineCap(1)


def poly(points,color,width=1.9,close=False):
    p=c.beginPath()
    p.moveTo(*points[0])
    for a in points[1:]:
        p.lineTo(a[0],a[1])
    if close:
        p.close()
    c.setFillColor(color)
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.drawPath(p,stroke=0 if close else 1,fill=1 if close else 0)


def series(xs,A,B,X,Y):
    path1=[(X(x),Y(A(x))) for x in xs]
    path2=[(X(x),Y(B(x))) for x in xs]
    poly(path1+path2[::-1],light,close=True)
    poly(path2,rust)
    poly(path1,sea)


def axes(x0,x1,y0,y1,X,Y,xt,yt,xlabel):
    for t,txt in yt:
        line(x0,Y(t),x1,Y(t))
        label(x0-7,Y(t)-3,txt,10,muted,False,'right')
    for t,txt in xt:
        line(X(t),y0-3,X(t),y0,muted)
        label(X(t),y0-16,txt,10,muted,False,'mid')
    line(x0,y0,x0,y1,muted)
    line(x0,y0,x1,y0,muted)
    label((x0+x1)/2,y0-32,xlabel,10,muted,True,'mid')


def density(x,b,a):
    return max(1,(b/max(x,a))**2)


def accumulated(x,b,a):
    return ((b/a)**4*min(x,a)**3+3*b**4*(1/a-1/max(a,min(x,b)))+
            max(0.,x**3-b**3))


def cover():
    page("pair",197)
    L=1000
    b=(.5/(1-1/L))**(1/3)
    a=b/L
    xs=[10**(-4+i/120) for i in range(481)]
    for j in [0,1]:
        s=44+247*j
        X=lambda x:s+194*(1+math.log10(x)/4)
        Y=(lambda y:41+116*math.log10(y)/6) if j==0 else (lambda y:41+116*y)
        name=("Density relative to edge","Fraction of own light enclosed")[j]
        label(s,181,name,11,ink,True)
        yt=[(1,'1'),(100,'100'),(1e4,'10k'),(1e6,'1M')] if j==0 else [(0,'0'),(.5,'0.5'),(1,'1')]
        axes(s,s+194,41,157,X,Y,[(1e-4,'.0001'),(.001,'.001'),(.01,'.01'),(.1,'.1'),(1,'1')],yt,"Normalized radius")
        for r,z,Q,color in [(b,a,2001,rust),(1,.5,5,sea)]:
            def curve(x):
                return density(x,r,z) if j==0 else accumulated(x,r,z)/Q
            poly([(X(x),Y(curve(x))) for x in xs],color,2.2)
    label(134,134,'Concentrated',10,rust,True)
    label(51,66,'Diffuse',10,sea,True)
    label(386,131,'Q = 2,001',10,rust,True)
    label(379,65,'Q = 5',10,sea,True)
    c.save()


def region():
    page("region",220)
    L=8.
    end=3-2/L
    X=lambda x:39+(x-1)/(end-1)*436
    Y=lambda y:41+(y-1)/28*152
    axes(39,475,41,193,X,Y,[(x,str(x)) for x in [1,1.5,2,2.5,2.75]],
         [(x,str(x)) for x in [1,8,15,22,29]],"Enclosed mass M")
    label(39,208,"Intrinsic light Q",11,ink,True)
    low=lambda m:(3*m-1)/(3-m)
    high=lambda m:1+2*L*(m-1)
    series([1+i/400*(end-1) for i in range(401)],low,high,X,Y)
    for m in [1.25,1.5,1.75,2,2.25,2.5]:
        line(X(m),Y(low(m)),X(m),Y(high(m)),muted,.7)
        for color,p in [(sea,low),(rust,high)]:
            dot(X(m),Y(p(m)),color,2.6)
    label(133,131,"Saturated core",11,rust,True)
    label(379,58,"Diffuse core",11,sea,True)
    label(392,205,"L = 8",10,ink,True)
    c.save()


def band():
    page("band",210)
    X=lambda x:38+x*439
    Y=lambda y:42+(y-1)*9.1
    axes(38,477,42,Y(16),X,Y,[(x,str(x)) for x in [0,.25,.5,.75,1]],
         [(y,str(y)) for y in [1,4,8,12,16]],"Normalized radius")
    label(38,194,"Density relative to edge",11,ink,True)
    def low(x):
        return max(1,min(4,.25/max(x,1.e-6)**2))
    def high(x):
        return max(min(16,.25/max(x,1.e-6)**2),min(4,1/max(x,1.e-6)**2))
    xs=[x/1200 for x in range(1201)]
    poly([(X(x),Y(low(x))) for x in xs]+[(X(x),Y(high(x))) for x in xs[::-1]],light,close=True)
    for fn in (low,high):
        poly([(X(x),Y(fn(x))) for x in xs],muted,.7)
    # M_min = 9/8. Outer normalized excess for the minimum is 3/7.
    # Inner capacity for the maximum is 1/16. Outer excess mass 5/16.
    k=(14/11)**2
    b=(1/8+5/16)**(1/3)
    for level,colour in [(lambda x:k,sea),(lambda x:(b/max(x,1.e-6))**2,rust)]:
        poly([(X(x),Y(min(high(x),max(low(x),level(x))))) for x in xs],colour,2.4)
    dot(X(.25),Y(4),ink,4)
    dot(X(1),Y(1),ink,3.5)
    label(165,87,'Measured  (1/4, 4)',10,ink,True)
    c.setFillColor(white)
    c.rect(162,112,172,62,stroke=0,fill=1)
    label(167,161,'High light    15 / 4',11,rust,True)
    label(167,141,'Low light      27 / 11',11,sea,True)
    label(167,119,'Shared total mass    3 / 2',10,muted)
    c.save()

def cusp():
    page("cusp",213)
    rows=list(csv.DictReader((out.parent/"results"/"cusp.csv").open()))
    rows=[r for r in rows if int(r["samples"])>=3]
    X=lambda x:53+420*math.log(x/3,2)/7
    Y=lambda y:43+135*math.log10(y/.003)/math.log10(1/.003)
    axes(53,473,43,178,X,Y,[(float(r['samples']),r['samples']) for r in rows],
         [(y,f"{100*y:g}%") for y in [.005,.01,.03,.10,.30,1]],"Interior sample radii")
    label(53,198,'Worst relative error',11,ink,True)
    line(53,Y(.01),473,Y(.01),ink,.75)
    for key,color in [('unrestricted_risk',rust),('with_mass_risk',sea)]:
        path=[(X(int(r['samples'])),Y(float(r[key]))) for r in rows]
        poly(path,color)
        for a,b in path:
            dot(a,b,color,3.1)
    label(265,152,'Samples alone',11,rust,True)
    label(89,98,'Samples and mass',11,sea,True)
    c.save()


def sampling():
    page("sampling",216)
    for j,x in enumerate([128,373]):
        label(x,199,["Even grid     /     4 central pixels",
                     "Odd grid     /     1 central pixel"][j],11,ink,True,'mid')
        y=111
        a=75
        c.setFillColor(light)
        c.setStrokeColor(sea)
        c.circle(x,y,(.48 if not j else 1/3)*a,stroke=1,fill=1)
        for i in range(-2,3):
            if not j and i%2:
                continue
            colour=muted if (i%2==0 and (j==0 or abs(i)==2)) else rule
            line(x+i*a/2,y-a,x+i*a/2,y+a,colour,.65 if j else (1 if not i%2 else 0))
            line(x-a,y+i*a/2,x+a,y+i*a/2,colour,.65 if j else (1 if not i%2 else 0))
        if j==1:
            for u in [-.75,-.25,.25,.75]:
                for v in [-.75,-.25,.25,.75]:
                    dot(x+a*u,y+a*v,ink,3)
        for u in [-.5,.5]:
            for v in [-.5,.5]:
                dot(x+a*u,y+a*v,rust,3.3)
        label(x,13,['Closest sample     1.473 R','Closest sample     1.061 R'][j],
              10,muted,True,'mid')
    c.save()


def nfw():
    page("nfw",175)
    rows=list(csv.DictReader((out.parent/"results"/"nfw.csv").open()))
    nums=[r for r in rows if r['code']=='release']
    unit=float(nums[0]['ref_nfw'])
    base=float(nums[0]['computed'])/unit
    prop=float(rows[1]['computed'])/unit
    X=lambda t:77+105*t
    for i in [0,.5,1,1.5,2,2.5,3,3.5]:
        line(X(i),38,X(i),137)
        label(X(i),24,f"{i:g}",10,muted,False,'mid')
    label(260,7,"Central J divided by the reference NFW value",10,muted,True,'mid')
    for j in range(3):
        y=120-34*j
        a,b=nums[2*j:2*j+2]
        label(65,y-4,"L = "+str(int(float(a['L']))),10,ink,True,'right')
        u,v=X(float(a["truth"])/unit),X(float(b["truth"])/unit)
        line(u,y,v,y,sea,3)
        dot(u,y,sea,2.8)
        dot(v,y,sea,2.8)
        label(v+8,y-3,f"{float(b['truth'])/unit:.3f}",10,sea,True)
    for z,k,color,off in [(base,'Release',rust,-5),(prop,'Proposal',ink,28)]:
        line(X(z),38,X(z),141,color,1.3)
        label(X(z)+off,151,k,10,color,True,'mid')
    label(320,151,'Equal-mass pairs',10,sea,True)
    c.save()


cover()
region()
band()
sampling()
cusp()
nfw()
