"""Regenerate the vector figure with Python and ReportLab."""
from math import hypot
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

c = Canvas(str(Path(__file__).with_name('paths.pdf')), pagesize=(540, 203), invariant=True)
c.setTitle("Two closed deposition paths")
ink, grey, blue, red, pale = map(HexColor, ['#102b40','#47637a','#006c74','#aa3d1e','#c3d3d8'])


def label(x, y, text, size=11, color=ink, weight=False, side='center'):
    c.setFillColor(color)
    c.setFont('Helvetica-Bold' if weight else 'Helvetica', size)
    getattr(c, {'left':'drawString', 'right':'drawRightString', 'center':'drawCentredString'}[side])(x, y, text)


def arrow(x, y, a, b, color):
    mag = hypot(a-x, b-y)
    u, v = (a-x)/mag, (b-y)/mag
    c.setLineWidth(1.9)
    c.setStrokeColor(color)
    c.line(x, y, a, b)
    cx, cy = (x+a)/2, (y+b)/2
    q = c.beginPath()
    q.moveTo(cx+6*u, cy+6*v)
    q.lineTo(cx-5*u+4*v, cy-5*v-4*u)
    q.lineTo(cx-5*u-4*v, cy-5*v+4*u)
    q.close()
    c.setFillColor(color)
    c.drawPath(q, fill=1, stroke=0)


for i in [0,1]:
    x, y = 64+i*273, 54
    X, Y = x+139, y+88
    label(x-54,184, ['A    Off-axis turn','B    Fixed-angle motion'][i],14,ink,True,'left')
    label(x-54,167,['Ring 4    /    mode 1','Ring 1    /    any positive mode'][i],11,grey,False,'left')
    pts = [(x,y),(x,Y),(X,Y),(X,y)]
    for j, (p, q) in enumerate(zip(pts, pts[1:]+pts[:1])):
        arrow(*p,*q, red if (j==2 or (i and j==0)) else blue)
    for k, p in enumerate(pts):
        c.setFillColor(ink)
        c.circle(*p, 4, stroke=0, fill=1)
        label(p[0]+(11 if k<2 else -11),p[1]+(8 if k in [0,3] else -15),str(k+1),10,grey,True)
    label(x-12,Y-4,['z+','5/8'][i],11,grey,False,'right')
    label(x-12,y-4,['z-','1/4'][i],11,grey,False,'right')
    label(x,y-19,'4',11,grey)
    label(X,y-19,'17/4',11,grey)
    label((x+X)/2,y-19,['radius','axial position'][i],10,grey)
    label(x-12,94,['phase','radius'][i],10,grey,False,'right')
    label((x+X)/2,100,['sum of defects','sum of defects'][i],10,grey)
    label((x+X)/2,83,['165 i / 51232','1 / 256'][i],13,ink,True)
c.setLineWidth(.6)
c.setStrokeColor(pale)
c.line(268,32,268,197)
label(270,7,'Steps with a nonzero endpoint defect are shown in red. Numbering starts at the lower left.',10,grey)
c.showPage()
c.save()
