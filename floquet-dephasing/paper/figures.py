"""Rebuild both paper figures from the recorded benchmark and the theorem."""
import json
import math
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

directory = Path(__file__).resolve().parent
data = json.loads((directory.parent/'tests/reference.json').read_text(encoding='utf8'))
ink, grey, cool, hot, line = map(HexColor, ['#102b40','#47637a','#006c74','#ab3d1b','#c6d4da'])
palette = list(map(HexColor,['#385f92','#08796f','#b24823','#805395']))


def text(x,y,s,n=11,color=ink,bold=False,align='left'):
    c.setFillColor(color)
    c.setFont('Helvetica-Bold' if bold else 'Helvetica', n)
    getattr(c,{'left':'drawString','center':'drawCentredString','right':'drawRightString'}[align])(x,y,s)


def rule(x,y,u,v,color=line,width=.7):
    c.setLineWidth(width)
    c.setStrokeColor(color)
    c.line(x,y,u,v)


c = Canvas(str(directory/'benchmark.pdf'),pagesize=(552,218),invariant=True)
c.setTitle('Thermal factors and coherence errors')
text(3,199,'A   Excited population',14,ink,True)
text(286,199,'B   Worst coherence error',14,ink,True)
text(3,181,'Driven two-level system',11,grey)
text(286,181,'Three levels, same physical dephasing',11,grey)
X=lambda t: 33+84*t
Y=lambda p: 39+150*(p-.2)
for i in [2,4,6,8,10]:
    y=Y(i/10)
    rule(33,y,243,y)
    text(26,y-3.5,f'{i/10:.1f}',10,grey,align='right')
for i in range(6):
    t=i/2
    text(X(t),24,f'{t:g}',10,grey,align='center')
text(138,6,'Time',11,grey,align='center')
a=data['drive']['down']
b=data['drive']['up']
d=data['drive']['extra_per_direction']
for extra,col,label in [(0,cool,'solver_heat'),(d,hot,'two_heat_factors')]:
    A,B=a+extra,b+extra
    z=c.beginPath()
    for i in range(251):
        t=i/100
        y=(B+A*math.exp(-(A+B)*t))/(A+B)
        (z.moveTo if i==0 else z.lineTo)(X(t),Y(y))
    c.setStrokeColor(col)
    c.setLineWidth(2)
    if extra:c.setDash(5,2)
    c.drawPath(z)
    c.setDash()
    c.setFillColor(col)
    c.circle(X(2.5),Y(data['drive']['data'][label]['final_excited_population']),2.8,fill=1,stroke=0)
rule(134,155,151,155,cool,2)
text(157,151,'One heat factor',10.3,cool,True)
c.setDash(4,2)
rule(134,138,151,138,hot,2)
c.setDash()
text(157,134,'Two heat factors',10.3,hot,True)
rule(268,0,268,212)
for row,(label,offset) in enumerate([('(-1, 0, 1)',0),('(0, 1, 2)',1)]):
    base=155-74*row
    text(286,base,label,11,ink,True)
    v=min(r['worst_coherence_error'] for r in data['qutrit'] if r['shift']==offset)
    for j,(caption,value,color) in enumerate([('Scalar',v,hot),('Projectors',data['s0']/3,cool)]):
        y=base-21-19*j
        text(286,y,caption,10.5,grey)
        c.setFillColor(color)
        c.rect(345,y-1,421*value,10,fill=1,stroke=0)
        text(351+421*value,y,f'{value:.4f}',10.2,color,True)
text(286,6,'Each bar uses its best admissible rates.',10.4,grey)
c.showPage()
c.save()

c=Canvas(str(directory/'regions.pdf'),pagesize=(544,271),invariant=True)
c.setTitle('Four possible active bounds')
x0,y0=48,34
side=213
# Draw narrow strips of constant colour. Adjacent strips overlap by a
# fraction of a point to avoid antialiasing gaps at ordinary display scales.
def active(x,y):
    v=((1-x*x-y*y)/3, (1-x)*(1-y)/2,
       2*(1-x-y*y)/5, 2*(1-y-x*x)/5)
    return v.index(max(v))
n=720
for j in range(n):
    last=-1
    for i in range(n-j+1):
        k=active((i+.5)/n,(j+.5)/n) if i<n-j else -1
        if k!=last:
            if last!=-1:
                c.setFillColor(palette[last])
                c.rect(x0+side*begin/n,y0+side*j/n,side*(i-begin)/n+.08,side/n+.15,
                       stroke=0,fill=1)
            last=k
            begin=i
for i in range(5):
    t=i/4
    text(x0+side*t,y0-15,f'{t:g}',10,grey,align='center')
    text(x0-6,y0+side*t-3,f'{t:g}',10,grey,align='right')
text(x0+side/2,2,'Left gap / span',10.5,grey,True,'center')
c.saveState()
c.translate(12,y0+side/2)
c.rotate(90)
text(0,0,'Right gap / span',10.5,grey,True,'center')
c.restoreState()
for a,b,s in [(.42,.42,'A'),(.065,.065,'B'),(.08,.34,'C'),(.34,.08,'D')]:
    text(x0+side*a,y0+side*b-4,s,12,HexColor('#ffffff'),True,'center')
text(282,235,'Active lower bound',14,ink,True)
text(282,216,'Examples with unit span',11,grey)
text(307,190,'Left gap',10.5,grey,True)
text(385,190,'Right gap',10.5,grey,True)
text(478,190,'Optimum',10.5,grey,True)
for i,(a,b,r) in enumerate([('1/2','1/2','1/6'),('0','0','1/2'),('1/10','3/10','81/250'),('3/10','1/10','81/250')]):
    y=168-27*i
    text(282,y,'ABCD'[i],12,palette[i],True)
    text(307,y,a)
    text(385,y,b)
    text(478,y,r)
rule(280,72,531,72)
text(282,52,'Each example makes just one bound tight.',10.7,grey)
text(282,33,'The optimum is for twice the coherence',10.7,grey)
text(282,18,'decay rate at unit bath strength.',10.7,grey)
c.showPage()
c.save()
