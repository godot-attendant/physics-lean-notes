"""Vector figures generated from the model in the paper and the two synthetic trials."""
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



gold = HexColor("#986900")
blue = HexColor("#1F5183")


def path(pts, color, weight=2, shade=None):
    draw = c.beginPath()
    draw.moveTo(*pts[0])
    for vertex in pts[1:]:
        draw.lineTo(*vertex)
    c.setStrokeColor(color)
    c.setLineWidth(weight)
    if shade is not None:
        draw.close()
        c.setFillColor(shade)
    c.drawPath(draw, stroke=1, fill=int(shade is not None))


def new(name, h, title):
    global c
    c = Canvas(str(out / (name+".pdf")), pagesize=(552,h), invariant=1)
    c.setTitle(title)
    c.setAuthor("Independent working paper")
    c.setLineCap(1)
    c.setLineJoin(1)


def price():
    new("price", 246, "One hold spends both room and time")
    X = lambda t: 46+61*t
    V = lambda y: 34+175*y
    label(2, 229, "A     FIRST HOLD ON THE QUIET BRANCH", 12, ink, True)
    path([(X(0),V(0)), (X(4),V(.8)), (X(0),V(.8))], rule, .6, light)
    for i in range(5):
        x = X(i)
        line(x, V(0), x, V(.8), rule, .45)
        label(x, V(0)-16, str(i), 11, muted, False, "mid")
    for i in [0, .2, .4, .6, .8]:
        line(X(0), V(i), X(4), V(i), rule, .45)
        label(X(0)-9, V(i)-3, f"{i:.1f}", 11, muted, False, "right")
    line(X(0), V(.8), X(4), V(.8), ink, 1.7)
    line(X(0), V(0), X(4), V(.8), sea, 2)
    line(X(0), V(.7), X(3), V(1.), rust, 2.1)
    dot(X(1), V(.8), rust)
    dot(X(7/3), V(.70+7/30), rust, 3)
    label(X(1)-5, V(.8)+12, "1", 11, rust, True, "right")
    label(X(7/3)-9, V(.70+7/30)+10, "7/3", 11, rust, True)
    label(165, 2, "hold length d", 11, muted, True, "mid")
    label(50, 188, "W", 11, ink, True)
    label(333, 190, "Radius above the lower endpoint A", 12, ink, True)
    for i, (color, t, s) in enumerate([
        (ink, "Ceiling on a quiet history", "W = 0.8"),
        (sea, "Cost of the current hold", "0.2 d"),
        (rust, "Cost including the next holds", "0.2 d + 0.1 (7 - d)")]):
        y = 154-52*i
        line(332,y,354,y,color,2.2)
        label(362,y-4,t,12,color,True)
        label(362,y-22,s,12,muted)
    c.save()


def plan():
    new("plan", 284, "Why equal observation times fail")
    X = lambda t: 46+65*t
    V = lambda y: 46+120*(y-8.2)
    label(2, 268, "B     ONE CALENDAR, TWO HORIZONS", 12, ink, True)
    for t in [0, 1, 3, 7]:
        line(X(t), V(8.2), X(t), V(9.72), rule)
    for y in [8.2, 8.6, 9., 9.2, 9.6]:
        line(X(0), V(y), X(7), V(y), rule, .5)
        label(35, V(y)-4, f"{y:.1f}", 11, muted, False, "right")
    for i, j in [(0,1), (1,3), (3,7)]:
        line(X(i)+5, 238, X(j)-5, 238, muted, 1.05)
        label(X((i+j)/2), 244, f"{j-i} unit"+("s" if j-i>1 else ""),11, muted, True, "mid")
    for t in range(8):
        label(X(t), V(8.2)-17, str(t), 11, muted, t in [0,1,3,7], "mid")
    path([(X(0),V(8.2)),(X(7),V(9.6))], rust, 2.1)
    line(X(0),V(9),X(7),V(9),ink,1.9)
    path([(X(0),V(9)), (X(1),V(9)),(X(3),V(9.2)),(X(7),V(9.6))], sea, 2.5)
    for t, y in [(0,9),(1,9),(3,9.2),(7,9.6)]:
        dot(X(t),V(y),sea)
    for t, y in [(3,9),(7,9)]:
        dot(X(t),V(y),ink)
    for x, color, s in [(45, sea, "Surge boundary"), (195, rust, "Surge lower limit"), (367, ink, "Quiet boundary")]:
        line(x,9,x+21,9,color,2.1)
        label(x+28,5,s,12,color,True)
    c.save()


def gate():
    new("gate", 268, "A growing relative gap does not imply an update")
    label(2, 250, "C     THE SAME RADIUS HISTORY AT TWO DIFFERENT RATES", 12, ink, True)
    data = list(csv.DictReader((out.parent/"results/branches.csv").open()))
    for side, start in enumerate([44, 323]):
        X = lambda s: start+198*s
        V = lambda y: 54+137*y
        for s in [0, .5, 1]:
            line(X(s), V(0), X(s), V(1), rule)
            label(X(s), V(0)-16, f"{s:g}", 11, muted, False, "mid")
        for y in [0, .5, 1]:
            line(X(0),V(y),X(1),V(y),rule,.5)
            label(start-10,V(y)-4, str(int(10+10*y)) if side == 0 else str(int(8*y)),
                  11,muted,False,"right")
        label(start,212, "Relative gap (%)" if side == 0 else "Suggested timescale", 13, ink, True)
        label(start+99,15,"fraction of hitting time",11, muted, True, "mid")
        Y = .5 / math.sqrt(math.pi)
        k = .0009*Y/9
        g = k*10.5
        cut = math.log(1.05)/k
        T = cut+.75/g
        def gap(t):
            H = 10*math.exp(k*t) if t<cut else 10.5+g*(t-cut)
            return 1-9/H
        pts = []
        for i in range(401):
            u = i/400
            z = gap(u*T)
            a = (z-.1)/.1 if side == 0 else (7.92-6.92*min(1.,(z/.15-.05)/.95))/8
            pts.append((X(u),V(a)))
        if side == 0:
            c.setDash(4,3)
            line(X(0),V(.5),X(1),V(.5),rust,1.2)
            c.setDash()
            label(X(.48),V(.5)+6,"draft setting",11,rust,True,"right")
            line(X(cut/T),V(0),X(cut/T),V(.46),rule,1.5)
            label(X(cut/T)+26,V(.1),"rate cap",11,muted)
        else:
            line(X(0),V(.99),X(1),V(.99),ink,2.2)
            label(X(.96),V(.99)-15,"upstream",11,ink,True,"right")
            label(X(.94),V(.22),"draft",11,sea,True,"right")
            for row in data:
                if row["revision"] == "draft" and row["case"].startswith("0.0011_"):
                    i = row["case"].split("_")[1]
                    if i.isdigit():
                        dot(X(int(i)/1000),V(float(row["suggestion_or_neg1"])/8),sea,3.5)
            label(X(.36),V(.72),"no suggestion at",11,rust,True,"mid")
            label(X(.36),V(.72)-14,"the lower rate",11,rust,True,"mid")
        path(pts,sea,2.3)
    c.save()


if __name__ == "__main__":
    price()
    plan()
    gate()
