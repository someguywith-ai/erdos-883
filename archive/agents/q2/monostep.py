# Q2: direct numerical check of Uniform Lemma steps 1-2: for n>=n_ref in a plateau, every option admissible at u_ref
# is admissible at u=6/n, has the same item/tag structure, and every item LB(u) >= LB(u_ref); x,y,rs monotone.
import sys, json, random
sys.path.insert(0,'/home/user/erdos883/agents/p1')
import p1core as C
from fractions import Fraction as F
r=random.Random(11)
allb=[b for b in C.boxes() if C.boxpar(b)[6]>=C.boxpar(b)[5]]
PL=[(81578,187890,34),(187891,1113958,34),(1113959,1616614,34),(1616615,7159294,66),(7159295,10**9,66)]
viol=0; checked=0; struct=0; adm=0
crit=[tuple(F(z) for z in b) for b in json.load(open('/home/user/erdos883/agents/p1/crit1000.json'))]
for (a,b,thr) in PL:
    uref=F(6,a)
    for trial in range(int(sys.argv[1])):
        box = r.choice(crit) if r.random()<0.4 else r.choice(allb)
        n = r.choice([a+1,a+2,a+3,a+4,a+5,r.randint(a,min(b,10*a)),r.randint(a,b)])
        u=F(6,n)
        for M in (400,200):
            c0=C.Ctx(uref,M,THRcoef=thr); c1=C.Ctx(u,M,THRcoef=thr)  # THR(n)<=THR_ref*u_ref handled: use coef*u_ref vs coef*u (smaller)
            opts=[('E',o) for o in C.options_explicit()]+[('B',jj) for jj in range(13)]
            for fam,o in opts:
                s0 = C.build_explicit(c0,box,*o) if fam=='E' else C.build_bulk(c0,box,o)
                if s0 is None: continue
                s1 = C.build_explicit(c1,box,*o) if fam=='E' else C.build_bulk(c1,box,o)
                checked+=1
                if s1 is None: adm+=1; print('ADMISSIBILITY LOST',a,n,box,fam,o,M); continue
                if len(s0['items'])!=len(s1['items']) or s0['tags']!=s1['tags']: struct+=1; print('STRUCT CHANGE',a,n,box,fam,o,M,len(s0['items']),len(s1['items'])); continue
                for (l0,w0,c0u),(l1,w1,c1u) in zip(s0['items'],s1['items']):
                    if l1<l0 or w1!=w0 or c1u!=c0u: viol+=1; print('LB DECREASE',a,n,box,fam,o,M,float(l0),float(l1)); break
                if s0['D']!=s1['D']: viol+=1; print('D changed')
print('checked',checked,'admissibility-lost',adm,'structure-changes',struct,'LB-decreases',viol)
