from pathlib import Path
import math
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



sys.path.insert(0,str(out.parent))
from solver import Channel,calculate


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


def thermal(p,u):
    return Channel((1-p)*(1-u*u),p*(1-u*u),u)


def doc(name,h):
    canvas=Canvas(str(out/(name+".pdf")),pagesize=(520,h),invariant=1,pageCompression=1)
    canvas.setTitle(name.replace("-"," ").title())
    return canvas


def gain(t):
    w=calculate(P,Q,t)
    return max(0,(w.assisted-w.bare)*500)


P,Q=thermal(.55,.9),thermal(.95,.8)
c=doc("gain",186)
X=lambda r: 36+468*r
Y=lambda b: 35+31*b
roots=[(106868-80*math.sqrt(919381))/224851,(8234-2*math.sqrt(813049))/28015,
       (8234+2*math.sqrt(813049))/28015,(8574-2*math.sqrt(1153729))/14165,
       (8574+2*math.sqrt(1153729))/14165,(106868+80*math.sqrt(919381))/224851]
label(36,174,"Extra correct decisions per 1,000 trials",11,ink,True)
label(504,174,"Two thermal channels",10,muted,False,"right")
for j in range(5):
    y=Y(j)
    line(X(0),y,X(1),y,rule if j==0 else HexColor("#d8e4e7"))
    label(25,y-3,str(j),10,muted,False,"right")
for j in range(11):
    x=X(j/10)
    label(x,17,f"{j/10:.1f}",10,muted,False,"mid")
for k in range(3):
    lo,hi=roots[2*k:2*k+2]
    points=[(X(r),Y(gain(r))) for r in (lo+(hi-lo)*i/700 for i in range(701))]
    polygon([(X(lo),Y(0))]+points+[(X(hi),Y(0))],HexColor("#b9dfd7"))
    path(points,sea,1.85)
    line(X(lo),31,X(hi),31,sea,3)
for r in [.18,.40,.78]:
    x,y=X(r),Y(gain(r))
    dot(x,y,sea,3)
    dx=-6 if r==.4 else 0
    label(x+dx,y+8,f"{gain(r):.2f}",10,sea,True,"right" if dx else "mid")
line(X(.5),35,X(.5),110,rust,1.1)
dot(X(.5),35,rust,3)
label(X(.5)+7,102,"Equal priors",10,rust,True)
label(X(.5)+7,89,"No gain",10,rust)
label(270,2,"Prior probability of the hotter channel",10,muted,False,"mid")
c.showPage()
c.save()

c=doc("records",279)
X=lambda x: 54+x*446
Y=lambda y: 38+165*(y-.1)/.12
label(54,262,"Optimal bias at a fixed mean",12,ink,True)
for i in range(7):
    h=.1+i*.02
    label(46,Y(h)-3,f"{h:.2f}",10,muted,False,"right")
    line(X(0),Y(h),X(1),Y(h),rule,.55)
for i in range(6):
    label(X(i/5),21,f"{i/5:.1f}",10,muted,False,"mid")
label(X(.5),4,"Ground population x",10,muted,False,"mid")
for x,color,name,dash in [(54,sea,"Quantum reference",None),(220,ink,"Classical record",[5,3]),
                          (363,rust,"One bare state",[2,2])]:
    path([(x,242),(x+27,242)],color,2,dash)
    label(x+33,239,name,10,color,True)
P,Q=thermal(.95,.9),thermal(.95,.8)
r=.55
b=r*P.up-(1-r)*Q.up
q=r*P.down-(1-r)*Q.down
a,d=2*r-1-b,2*r-1-q
z=r*P.coherence-(1-r)*Q.coherence


def readings(x):
    y=1-x
    w=2*abs(z)*math.sqrt(x*y)
    return (abs(b)*x+abs(q)*y+max(abs(a*x+d*y),math.hypot(a*x-d*y,w)),
            x*(abs(a)+abs(b))+y*(abs(q)+abs(d)),
            max(abs(2*r-1),math.hypot((a-b)*x-(d-q)*y,w)))


for i,color,dash in [(0,sea,None),(1,ink,[5,3]),(2,rust,[2,2])]:
    path([(X(t/500),Y(readings(t/500)[i])) for t in range(501)],color,1.9,dash)
    dot(X(.5),Y(readings(.5)[i]),color,3.4)
label(3,211,"Bias",10,muted,True)
for i,(x,col) in enumerate([(54,sea),(220,ink),(363,rust)]):
    label(x+33,225,"%.6f at x = 0.5"%readings(.5)[i],9.5,col)
c.showPage()
c.save()

c=doc("temperature",331)
X=lambda r: 55+438*r
Y=lambda p: 58+426*(p-.5)
sea_tint=HexColor("#abd8d1")
rust_tint=HexColor("#ffdab7")
u,v=.9,.8
alpha=v/(u+v)
beta=(1-v*v)/(2-u*u-v*v)
star=1/(1+u*v)


def outer(p):
    T=p*(1-p)
    G=(u-v)**2
    S=2-u*u-v*v
    K=1-v*v
    a=G+T*S*S
    d=G+2*T*S*K
    c=T*K*K
    q=math.sqrt(max(0,d*d-4*a*c))
    return ((d-q)/(2*a),(d+q)/(2*a))


def hole(p):
    a=1-p*(1-u*u)
    d=1-p*(1-v*v)
    return ((d+v)/(a+d+u+v),(v-d)/(u+v-a-d))


def fill_pair(f,p0,shade,stroke):
    pts=[p0+(1-p0)*j/900 for j in range(901)]
    left=[(X(f(p)[0]),Y(p)) for p in pts]
    right=[(X(f(p)[1]),Y(p)) for p in pts]
    polygon(left+right[::-1],shade)
    path(left,stroke,1)
    path(right,stroke,1)


label(55,316,"Shared bath     /     survival amplitudes 0.90 and 0.80",12,ink,True)
for x,col,t in [(55,sea_tint,"Both experiments"),(222,rust_tint,"Fixed energy only"),(389,white,"Neither")]:
    c.setFillColor(col)
    c.setStrokeColor(rule)
    c.rect(x,291,20,11,fill=1,stroke=1)
    label(x+27,292,t,10,ink,True)
for i in range(6):
    p=.5+i/10
    line(55,Y(p),493,Y(p))
    label(44,Y(p)-3,f"{p:.1f}",10,muted,False,"right")
    label(X(i/5),41,f"{i/5:.1f}",10,muted,False,"mid")
fill_pair(outer,.5,sea_tint,sea)
fill_pair(hole,star,rust_tint,rust)
line(X(alpha),Y(star),X(alpha),Y(1),white,2.7)
line(X(beta),Y(.5),X(beta),Y(1),white,2.7)
path([(55,Y(star)),(X(alpha),Y(star))],rust,1,[3,2])
dot(X(alpha),Y(star),rust,3)
label(60,Y(star)+13,"p = 25 / 43",10,rust,True)
label(X(alpha)-7,278,"8 / 17",9,ink,True,"right")
label(X(beta)+6,278,"36 / 55",9,ink,True)
label(3,277,"p",11,muted,True)
label(274,23,"Prior probability of the slower channel",10,muted,False,"mid")
label(55,4,"White vertical cuts exclude a single prior. Their drawn width is illustrative.",10,muted)
c.showPage()
c.save()
