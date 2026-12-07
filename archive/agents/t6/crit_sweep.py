import subprocess,sys
from fractions import Fraction as F
res=[]
A=[F(i,20) for i in range(7,21)]; B=[F(0),F(1,20),F(1,10),F(1,5)]; C=[F(4,5),F(17,20),F(9,10),F(19,20)]
for a in A:
  for b in B:
    for c in C:
        o=subprocess.run(['python3','box_exact.py','140317',str(a),str(b),str(c)],capture_output=True,text=True).stdout.splitlines()
        ex=[l for l in o if l and (l[0].isdigit() or l[0]=='-')]; bl=[l for l in o if l.startswith('BULK') and 'None' not in l]
        e=F(ex[0].split()[1]) if ex else None; bu=F(bl[0].split()[1]) if bl else None
        res.append((min(x for x in (e,bu) if x is not None) if (e is not None or bu is not None) else None,e,bu,(a,b,c)))
res=[r for r in res if r[0] is not None]; res.sort()
for r in res[:5]: print(float(r[0]),float(r[1]) if r[1] is not None else None,float(r[2]) if r[2] is not None else None,[str(z) for z in r[3]])
print(len(res),'boxes')
