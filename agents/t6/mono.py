import subprocess,random
from fractions import Fraction as F
H=F(1,20); out=[]
a=H
while a<2:
    b=F(0)
    while b<min(a+H,1):
        c=F(0)
        while c<1: out.append((a,b,c)); c+=H
        b+=H
    a+=H
random.seed(11); sel=random.sample(out,70)
def m(n,box):
    o=subprocess.run(['python3','box_exact.py',str(n),*map(str,box)],capture_output=True,text=True).stdout.splitlines()
    ex=[l for l in o if l and (l[0].isdigit() or l[0]=='-')]
    bl=[l for l in o if l.startswith('BULK') and 'None' not in l]
    return (F(ex[0].split()[1]) if ex else None),(F(bl[0].split()[1]) if bl else None)
bad=0;tot=0
for box in sel:
    r1=m(140317,box); r2=m(300000,box); r3=m(2000000,box)
    for x,y,z in zip(r1,r2,r3):
        if x is None or y is None or z is None: continue
        tot+=1
        if not (x<=y<=z): bad+=1; print('NONMONO',box,float(x),float(y),float(z))
print('monotone checks',tot,'violations',bad)
