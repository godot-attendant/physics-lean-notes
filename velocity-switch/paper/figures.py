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




def data(name):
    with (out.parent/"results"/(name+".csv")).open() as f:
        return list(csv.DictReader(f))


def page(name,height):
    global c
    c=Canvas(str(out/(name+".pdf")),pagesize=(500,height),invariant=1)
    c.setTitle("The switched sky  /  "+name)


def poly(pts,color,width):
    path=c.beginPath()
    path.moveTo(*pts[0])
    for a in pts[1:]:
        path.lineTo(*a)
    c.setStrokeColor(color)
    c.setLineWidth(width)
    c.drawPath(path)


def geometry():
    page("geometry",166)
    L,R,B,T=41,211,35,134
    for x in (L,R):
        line(x,B,x,T,sea,2)
    for y in (B,T):
        line(L,y,R,y,sea,2)
    c.setDash(5,3)
    line(L,T,R,B,rust,1.8)
    line(L,B,R,T,rust,1.8)
    c.setDash()
    for x,y,z,name in [(L,T,"+","a+"),(L,B,"-","a-"),(R,T,"-","b+"),(R,B,"+","b-")]:
        dot(x,y,ink,10)
        label(x,y-4,z,14,white,True,"mid")
        label(x,y+(17 if y==T else -24),name,11,ink,True,"mid")
    for y in (B,T):
        label(126,y+(9 if y==T else -16),"0.9500005",10.5,sea,True,"mid")
    label(23,81,"b",11,sea,True,"mid")
    label(227,81,"b",11,sea,True,"mid")
    line(250,10,250,156)
    label(273,141,"PAIRWISE CUTOFF",10,muted,True)
    line(273,116,304,116,sea,2)
    label(314,112,"200 modes on four edges",11,sea,True)
    c.setDash(5,3)
    line(273,91,304,91,rust,2)
    c.setDash()
    label(314,87,"20 modes on two diagonals",11,rust,True)
    label(273,58,"The signs give the coefficients",11,ink)
    label(273,42,"before division by two. The drawing",11,ink)
    label(273,26,"magnifies the vertical separation.",11,ink)
    c.save()


def scan():
    page("frequency",250)
    rows=data("scan")
    X=lambda x:55+x*5.3
    Y=lambda y:31+(y+25)*5
    for y in (-25,-20,-15,-10,-5,0,5,10):
        line(X(0),Y(y),X(80),Y(y),ink if y==0 else rule,1.1 if y==0 else .5)
        label(X(0)-9,Y(y)-3,str(y),10,muted,False,"right")
    for x in range(0,81,10):
        label(X(x),17,str(x),10,muted,False,"mid")
    label(267,1,"Dimensionless frequency",11,ink,True,"mid")
    label(X(0),232,"Contrast variance per unit power, multiplied by 1,000",12,ink,True)
    for key,col,x,title in [("L200",sea,55,"Uniform 200"),("L20",ink,179,"Uniform 20"),
                           ("signed_contrast",rust,302,"Pairwise 20 / 200")]:
        pts=[(X(float(r["x"])),Y(1000*float(r[key]))) for r in rows]
        poly(pts,col,1.8 if col==rust else 1.15)
        line(x,219,x+23,219,col,2)
        label(x+31,215,title,10,col,True)
    x,y=X(28),Y(-21.909032)
    dot(x,y,rust,3.1)
    line(x+5,y,x+48,y,rust,1.)
    label(x+54,y-3,"Verified at 28",10.8,rust,True)
    c.save()


def cloud():
    page("amplification",237)
    records=[row for row in data("clusters") if row["power"]=="tt" and row["r"] in ("80","160")]
    X=lambda x:49+x*.413
    Y=lambda y:29+y*.55
    label(50,219,"Independent noise needed for one normalized contrast",12,ink,True)
    label(50,202,"Standard deviation in km/s",10,muted)
    for y in range(0,301,50):
        line(X(0),Y(y),X(1024),Y(y))
        label(41,Y(y)-3,str(y),10,muted,False,"right")
    for x in (0,128,256,384,512,640,768,896,1024):
        label(X(x),16,str(x),10,muted,False,"mid")
    label(263,1,"Number of distinct directions",11,ink,True,"mid")
    for r,col,x in [("80",sea,267),("160",rust,377)]:
        pts=[(X(float(row["N"])),Y(float(row["sigma_required"]))) for row in records if row["r"]==r]
        poly(pts,col,1.35)
        for p,q in pts:
            dot(p,q,col,2.25)
        dot(x,205,col,2.7)
        label(x+8,202,r+" Mpc/h",10,col,True)
    c.setDash(3,3)
    line(X(584),Y(0),X(584),Y(150.417),ink,1)
    c.setDash()
    dot(X(584),Y(150.417),ink,3.2)
    label(X(584)+11,Y(150)-12,"584 directions",10,ink,True)
    label(X(584)+11,Y(150)-24,"150.42 km/s",10,ink)
    c.save()


def repair():
    page("frontier",198)
    records=data("repairs")
    X=lambda v:46+v*16.8
    Y=lambda v:27+v*11.9
    label(46,183,"Smallest worst cross-entry edit, multiplied by 1,000",11.8,ink,True)
    for y in range(0,13,2):
        line(X(0),Y(y),X(25),Y(y))
        label(38,Y(y)-3,str(y),10,muted,False,"right")
    for x in (0,5,10,15,20,25):
        label(X(x),15,str(x),10,muted,False,"mid")
    label(260,1,"Added variance per object, multiplied by 1,000",10.5,ink,True,"mid")
    poly([(X(0),Y(10.954516)),(X(21.909032),Y(0)),(X(25),Y(0))],sea,2.3)
    for row in records:
        dot(X(1000*float(row["noise_var"])),Y(1000*float(row["sign_LP"])),rust,2.9)
    label(X(12),Y(10),"Fixed within-group blocks",11,ink,True)
    line(X(12),Y(8.4),X(12)+22,Y(8.4),sea,2.)
    label(X(12)+30,Y(8.4)-3,"Analytic optimum",10,sea)
    dot(X(12)+11,Y(7),rust,3)
    label(X(12)+30,Y(7)-3,"LP lower bound",10,rust)
    c.save()


if __name__=="__main__":
    geometry()
    scan()
    cloud()
    repair()
