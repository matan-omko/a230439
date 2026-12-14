"""Generate the exact meander shown in the proof. Requires reportlab."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

c=canvas.Canvas('joint.pdf',pagesize=(536,156),invariant=True)
teal=HexColor('#00675e')
navy=HexColor('#162c45')
gold=HexColor('#b34921')
gray=HexColor('#536679')
light=HexColor('#ced8da')
def label(x,y,s,color,size=10,b=False):
    c.setFont('Helvetica-Bold' if b else 'Helvetica',size)
    c.setFillColor(color)
    c.drawCentredString(x,y,s)

def vertex(i):
    return 48+(i-1)*55
y=77
c.setLineWidth(0.8)
c.setStrokeColor(light)
c.line(25,y,509,y)
c.setLineWidth(2)
for i,j,direction in [(2,5,1),(3,4,1),(6,9,1),(7,8,1),(1,4,-1),(2,3,-1),(5,8,-1),(6,7,-1)]:
    x1,x2=vertex(i),vertex(j)
    c.setStrokeColor(teal if direction==1 else navy)
    h=direction*(31 if j-i==1 else 75)
    c.bezier(x1,y,x1,y+h,x2,y+h,x2,y)
for i in range(1,10):
    x=vertex(i)
    c.setStrokeColor(gold if i==5 else navy)
    c.setFillColor(gold if i==5 else HexColor('#ffffff'))
    c.setLineWidth(1.2)
    c.circle(x,y,10,stroke=1,fill=1)
    label(x,y-3.4,str(i),HexColor('#ffffff') if i==5 else navy,10,True)
for i,d in [(1,1),(5,1),(4,-1),(8,-1)]:
    x=vertex(i)+27.5
    c.setLineWidth(2.1)
    c.setStrokeColor(gold)
    c.line(x,y+d*3,x,y+d*16)
label(49,142,'A',teal,10,True)
label(487,5,'B',navy,10,True)
label(207,142,'left piece',gray,9)
label(329,5,'right piece',gray,9)
c.showPage()
c.save()
