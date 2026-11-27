import subprocess,sys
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
print(len(out),file=sys.stderr)
step=int(sys.argv[2]); off=int(sys.argv[3])
mE=mB=None
for i,(a,b,c) in enumerate(out):
    if i%step!=off: continue
    o=subprocess.run(['python3','box_exact.py',sys.argv[1],str(a),str(b),str(c)],capture_output=True,text=True).stdout.splitlines()
    ex=[l for l in o if l[0].isdigit() or l[0]=='-']
    if ex:
        v=F(ex[0].split()[1]);
        if mE is None or v<mE[0]: mE=(v,(a,b,c))
    bl=[l for l in o if l.startswith('BULK')]
    if bl and 'None' not in bl[0]:
        v=F(bl[0].split()[1])
        if mB is None or v<mB[0]: mB=(v,(a,b,c))
print('sampled worst explicit',float(mE[0]),mE[0],mE[1],'| bulk',float(mB[0]),mB[1])
