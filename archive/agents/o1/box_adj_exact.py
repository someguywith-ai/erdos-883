# independent Fraction re-implementation of R6/R2 explicit-defect Hall margin for ONE box
import itertools, sys
from fractions import Fraction as F
from bisect import bisect_left
import os
n=int(sys.argv[1]); a,b,c=map(F,sys.argv[2:5]); H=F(1,20); Mc=int(os.environ.get('MC','200')); RES=int(os.environ.get('RES','16')); C0=int(os.environ.get('C0','6'))
q=F(n,6); cU,cT=533,799; eps=F(61,10**7)
P=[5,7,11,13,17,19,23,29,31]; Pr=1
for p in P: Pr*=p
sig={}
for bits in itertools.product((0,1),repeat=9):
    dens=F(1);rho=F(1)
    for p,bt in zip(P,bits):
        if bt: dens*=F(1,p); rho*=1-F(1,p)
        else: dens*=1-F(1,p)
    v=max(F(1,2),F(9,10)*rho)
    sig.setdefault(v,F(0)); sig[v]+=dens
assert sum(sig.values())==1
vals=sorted(sig)
def pop(total,atom):
    V=[F(1,2)]+vals; C=[atom]; acc=atom
    for v in vals: acc+=total*sig[v]; C.append(acc)
    return V,C
U=pop(2,6*eps+F(cU)/q); T=pop(1,6*eps+F(cT)/q)
def Qf(pp,s):
    V,C=pp; return V[min(bisect_left(C,s),len(V)-1)]
def Fm(pp,y):
    V,C=pp; i=bisect_left(V,y); return F(0) if i==0 else C[i-1]
def cells(pp,lo,hi):
    if hi<=lo: return [],F(0)
    w=(hi-lo)/Mc; return [Qf(pp,lo+w*i) for i in range(Mc)],w
def iseq(x):
    m=len(x); s=[None]*m; s[0::2]=x[::-1][:(m+1)//2]; s[1::2]=x[:m//2]; return s
def hall(LB,W):
    o=sorted(range(len(LB)),key=lambda i:LB[i]); s=F(0); best=None
    for i in o:
        s+=W[i]; d=LB[i]-s; best=d if best is None or d<best else best
    return best-F(2,Mc)
pos=lambda x: x if x>0 else F(0)
kl=a; kh=a+H; rh=min(b+H,kh,F(1)); muh=c+H; d=kh-b; dE=min(d,F(2)); dS=min(d-dE,F(1))
jlo=max(F(0),muh-(1-rh)); jhi=min(kl,muh)
rs=Qf(U,kl); W1=1/q; SH=4/q; THR=F(2**5+2)/q
Xs=[F(1,2)+F(i,100) for i in range(51)]
okx=[x for x in Xs if (rs-Fm(T,x))-rh>THR]; oky=[y for y in Xs if kl-Fm(U,y)-2*(1-rs)>THR]
x=max(okx) if okx else None; y=max(oky) if oky else None
print('rs',float(rs),'x',x,'y',y,'jrange',float(jlo),float(jhi))

def runs_max(LB,TG):
    ch={}
    for lb,tg in zip(LB,TG):
        if tg is None: continue
        ch.setdefault(tg[:2],{})[tg[2]]=lb
    best=0
    for v in sorted(set(LB)):
        tot=0
        for key,d in ch.items():
            prev=False
            for cc in sorted(d):
                inn=d[cc]<=v
                if inn and not prev: tot+=1
                prev=inn
        best=max(best,tot)
    return best
def W2(n):
    ps=[5,7,11,13,17,19,23,29,31,37,41,43]; best=0
    def rec(i,pa,pb,cnt):
        nonlocal best
        best=max(best,cnt)
        if i==len(ps): return
        p=ps[i]
        if pa*p<=n: rec(i+1,pa*p,pb,cnt+1)
        if pb*p<=n: rec(i+1,pa,pb*p,cnt+1)
        rec(i+1,pa,pb,cnt)
    rec(0,1,1,0); return best
need=F(2**W2(n)+RES)/q+F(35,10**6)
res=[]
for jj in range(13):
    j=jlo+(jhi-jlo)*F(jj,12)
    for kind in ('TU','UU'):
        for orient in (0,1):
            t=muh-j
            if t>1-rh or t<0: continue
            if kind=='TU' and (x is None or j<W1): continue
            if kind=='UU' and (y is None or j<2/q): continue
            # S2 tight-option rule (only removes options)
            if t>=2/q and t>=1-rh-2/q and (F(3,4)-dE-dS)<F(1,5): continue
            if j>=kl-2/q and (F(1,2)-dE)<F(1,5): continue
            nb=j if j>=3*W1 else F(0)
            bx,bw=cells(U,kl-SH-nb,kl-SH) if nb>0 else ([],F(0))
            TG=[]
            if len(bx)>=2:
                inter=iseq(bx[:-1]); bpath=[rs]+inter+[bx[-1]]; bend=bx[-1]
            elif len(bx)==1: inter=[]; bpath=[rs,bx[0]]; bend=bx[0]
            else: inter=[]; bpath=[rs]; bend=rs
            uut0=(kind=='UU' and t==0)
            if uut0: inter=iseq(bx); bpath=[y]+inter+[rs]; bend=None
            LB=[];W=[]
            if len(bpath)>1:
                pp=[bpath[i]*bpath[i+1] for i in range(len(bpath)-1)]
                w=[bw if bw>0 else W1]*len(pp); w[0]=W1
                if len(pp)>1: w[-1]=W1
                LB+=[pos(3*p-dE-dS)+pos(p-rh-t) for p in pp]; W+=w
                TG+=[(0,(i-1)%2,(i-1)//2) if 1<=i<=len(pp)-2 else None for i in range(len(pp))]
            if t>0:
                tx,tw=cells(T,1-rh-t-SH,1-rh-SH); s0=iseq(tx); s1=s0[::-1] if orient else s0
                seq=[x if kind=='TU' else y]+s1+[bend]
                pe=[seq[i]*seq[i+1] for i in range(len(seq)-1)]
                w=[tw]*len(pe); w[0]=W1; w[-1]=W1
                LB+=[2*p-dE for p in pe]; W+=w
                L=len(s0)
                for i in range(len(pe)):
                    if 1<=i<=len(pe)-2:
                        ii=i-1
                        if orient: ii=(L-2)-ii
                        TG.append((1,ii%2,ii//2))
                    else: TG.append(None)
            elif kind=='TU': continue
            raw=hall(LB,W)+F(2,Mc)          # Hall margin without any cell allowance
            R=runs_max(LB,TG)
            allow=(nb/Mc if uut0 else 2*nb/Mc)+t/Mc+F(R+C0)/q
            adj=raw-allow
            res.append((adj,raw,R,kind,jj,orient))
res.sort(reverse=True)
best=res[0]
print('n',n,'box',(str(a),str(b),str(c)),'M',Mc,'best adj',float(best[0]),'raw(no allowance)',best[1],'RUNS',best[2],best[3:],
      'need',float(need),'gap_demands',float((best[0]-need)*q),'PASS' if best[0]>=need else 'FAIL')
