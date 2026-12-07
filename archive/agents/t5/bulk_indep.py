# Independent straightforward Fraction implementation of certify_883_bulk.py written from its docstring/model.
import sys, itertools, random, bisect
from fractions import Fraction as F
sys.path.insert(0,'/home/user/erdos883/agents/t2a'); sys.argv=['x','left']
import exact_cert as T2A
PR=[5,7,11,13,17,19,23,29,31]; eta=F(1,10); eps=F(464,10**8); M=200
items=[]
for bits in itertools.product((0,1),repeat=9):
    d=F(1); r=F(1)
    for p,b in zip(PR,bits):
        if b: d*=F(1,p); r*=F(p-1,p)
        else: d*=F(p-1,p)
    items.append((max(F(1,2),(1-eta)*r),d))
items.sort(key=lambda t:t[0])
def pop(total):
    V=[F(1,2)]+[v for v,_ in items]; C=[]; acc=6*eps
    C.append(acc)
    for _,m in items: acc+=total*m; C.append(acc)
    return V,C
UV,UC=pop(2); TV,TC=pop(1)
def Q(V,C,s,mode):
    i=bisect.bisect_left(C,s) if mode=='left' else bisect.bisect_right(C,s)   # count of C entries <s (left)  -- numpy searchsorted semantics
    return V[min(i,len(V)-1)]
def cellvals(V,C,a,b,mode):
    return [Q(V,C,a+(b-a)*i/M,mode) for i in range(M)] if b>a else []
def inter(x):
    n=len(x); first=list(reversed(x))[:(n+1)//2]; second=x[:n//2]
    seq=[]
    for i in range(n): seq.append(first[i//2] if i%2==0 else second[i//2])
    return [seq[i]*seq[i+1] for i in range(n-1)]
def marg(kl,rh,dE,dS,muh,j,mode):
    t=muh-j
    if t>1-rh: return None
    bx=cellvals(UV,UC,kl-j,kl,mode); tx=cellvals(TV,TC,1-rh-t,1-rh,mode)
    pairs=[]
    if len(bx)>1:
        for p in inter(bx): pairs.append((max(0,3*p-dE-dS)+max(0,p-rh-t),(kl-(kl-j))/M))
    if len(tx)>1:
        for p in inter(tx): pairs.append((max(0,2*p-dE),(1-rh-(1-rh-t))/M))
    if not pairs: return F(99)
    pairs.sort(key=lambda z:z[0]); s=F(0); best=None
    for lb,w in pairs:
        s+=w; v=lb-s
        best=v if best is None or v<best else best
    return best-F(2,M)
def box(i,l,c,mode='left'):
    h=F(1,20); kl=i*h; kh=kl+h; rl=l*h; rh=min(rl+h,kh,F(1)); muh=c*h+h
    d=kh-rl; dE=min(d,F(2)); dS=min(d-dE,F(1))
    jlo=max(F(0),muh-(1-rh)); jhi=min(kl,muh)
    if jhi<jlo: return 'strip'
    ms=[marg(kl,rh,dE,dS,muh,jlo+(jhi-jlo)*q/12,mode) for q in range(13)]
    ms=[m for m in ms if m is not None]
    return max(ms) if ms else 'nojfeas'
if __name__=="__main__":
    rng=random.Random(5); allb=T2A.box_list(); S=rng.sample(allb,200)
    # also include the claimed worst box and some near-worst
    S=[(11,0,19)]+S
    mism=0; worst=None
    for (i,l,c) in S:
        mine=box(i,l,c); t2=T2A.do_box((i,l,c))
        if t2[1]!='ok': 
            if mine!=t2[1]: mism+=1; print("MISMATCH",i,l,c,mine,t2[1])
            continue
        if mine=='strip' or mine!=t2[2]:
            # T2a uses integer lattice for positions; compare
            mism+=1; print("MISMATCH",i,l,c,mine,t2[2])
        if worst is None or mine<worst[0]: worst=(mine,(i,l,c))
    print("sample",len(S),"mismatches",mism,"worst in sample",worst[0],float(worst[0]),worst[1])
