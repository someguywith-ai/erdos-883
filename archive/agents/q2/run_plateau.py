import sys, json, math
sys.path.insert(0,'/home/user/erdos883/agents/q2'); sys.path.insert(0,'/home/user/erdos883/agents/p1')
import p1core as C, plateau
from fractions import Fraction as F
P=[p for p in range(5,300) if all(p%d for d in range(2,int(p**.5)+1))]
BK=[]
for k in range(1,22):
    pr=P[:k]; tot=math.prod(pr); best=min(max(a,tot//a) for a in (math.prod(pr[i+1] for i in range(k-1) if m>>i&1) for m in range(1<<(k-1))))
    BK.append(best)
def W2(n): return sum(1 for b in BK if b<=n)
def Wn(n):
    w=0;p=1
    while p*P[w]<=n: p*=P[w]; w+=1
    return w
C.W2=W2; C.Wn=Wn
boxes=[tuple(F(z) for z in b) for b in json.load(open('out/test_boxes.json'))]
ns=json.load(open('out/plateau_ns.json'))
for pi in sys.argv[1:]:
    for n in ns[pi]:
        for b in boxes:
            r=plateau.boxval(n,b)
            print(pi, n, n%6, W2(n), Wn(n), ','.join(map(str,b)), r, flush=True)
