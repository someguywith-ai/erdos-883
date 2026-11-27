"""Constructive checker: given A (|A|=f(n)+1), try to BUILD C_{2m+1} (m<=q) with the 'single defect' cycle shape
 b1 - t1 - c - t2 ... tt - pad - b2 - w - b3 ... bj - w - b1   (TU defect, t+j=m+1)
 b1 - b2 - [pad t1 c ... tt pad] - b3 - w ... bj - w - b1       (UU defect; t=0 variant: b1 b2 w b3 ... bj w b1)
using bipartite matching (SDR) for the connectors/pads/links; then VERIFY the cycle (distinct, in A, gcd=1, length 2m+1).
Failures of THIS heuristic are reported (they are not counterexamples to the theorem)."""
import random, math, sys, itertools
from math import gcd
def f(n): return n//2+n//3-n//6
def kuhn(cands):            # cands: list of lists -> matching list or None
    match={}; 
    def aug(i,seen):
        for v in cands[i]:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v],seen):
                match[v]=i; return True
        return False
    sys.setrecursionlimit(10000)
    for i in sorted(range(len(cands)),key=lambda i:len(cands[i])):
        if not cands[i] or not aug(i,set()): return None
    res=[None]*len(cands)
    for v,i in match.items(): res[i]=v
    return res
def verify(C,A,L):
    assert len(C)==L and len(set(C))==L and all(x in A for x in C)
    assert all(gcd(C[i],C[(i+1)%L])==1 for i in range(L)); return True
def build(Aset,m,rng,attempts=4):
    Ea=[x for x in Aset if x%6 in(2,4)]; Ta=[x for x in Aset if x%6==3]; Sa=[x for x in Aset if x%6==0]
    Ua=[x for x in Aset if x%6 in(1,5)]; W=Ea+Sa
    k=len(Ua)
    wt={}
    def weight(x):
        if x not in wt: wt[x]=sum(1 for e in W if gcd(e,x)>1)
        return wt[x]
    js=sorted({j for j in [1,2,3,m//4,m//2,3*m//4,m-1,m,m+1] if 1<=j<=min(k,m+1)}|{min(k,m)},reverse=True)
    for j in js:
        t=m+1-j
        if t>len(Ta): continue
        Us=sorted(Ua,key=weight)[:j]
        Ts=sorted(Ta,key=weight)[:t]
        for att in range(attempts):
            Ub=Us[:]; Tb=Ts[:]
            if att==0: Ub=Ub[::-1]  # heavy first
            else: rng.shuffle(Ub); rng.shuffle(Tb)
            # force a defect edge: prefer coprime pair among lightest bridges / swap in a coprime vertex
            if att%2==0 and j>=2:
                found=False
                for x in range(len(Ub)):
                    for y in range(x+1,len(Ub)):
                        if gcd(Ub[x],Ub[y])==1: Ub[0],Ub[x]=Ub[x],Ub[0]; Ub[1],Ub[y if y!=0 else x]=Ub[y if y!=0 else x],Ub[1]; found=True;break
                    if found:break
                if not found:
                    # bring in any coprime unit pair from all of U
                    pr=[(x,y) for x in Ua[:60] for y in Ua[:60] if x<y and gcd(x,y)==1][:1]
                    if pr and len(Ub)>=2:
                        Ub=[v for v in Ub if v not in pr[0]]; Ub=[pr[0][0],pr[0][1]]+Ub[:j-2]
            elif t>=1:
                cp=[(u,tt) for u in Ub for tt in Ta if gcd(u,tt)==1][:1] if t>=1 else []
                if not cp:
                    cp=[(u,tt) for u in Ua[:80] for tt in Ta[:80] if gcd(u,tt)==1][:1]
                if cp:
                    u0,t0=cp[0]
                    Ub=[u0]+[v for v in Ub if v!=u0][:j-1]; Tb=[t0]+[v for v in Tb if v!=t0][:t-1]
            for mode in ('TU','UU'):
                if mode=='TU':
                    if t<1: continue
                    # b1 - tchain - pad - b2 ... bj - w - b1
                    b=Ub; tc=Tb
                    if gcd(b[0],tc[0])!=1: continue
                    dem=[]; kind=[]
                    for i in range(t-1): dem.append((tc[i],tc[i+1])); kind.append('E')
                    dem.append((tc[-1],b[1] if j>1 else b[0])); kind.append('E')
                    for i in range(1,j): dem.append((b[i],b[(i+1)%j])); kind.append('W')
                else:
                    if j<2 or gcd(Ub[0],Ub[1])!=1: continue
                    b=Ub; tc=Tb; dem=[]; kind=[]
                    if t>=1:
                        dem.append((b[1],tc[0])); kind.append('E')
                        for i in range(t-1): dem.append((tc[i],tc[i+1])); kind.append('E')
                        dem.append((tc[-1],b[2%j])); kind.append('E')
                        for i in range(2,j): dem.append((b[i],b[(i+1)%j])); kind.append('W')
                    else:
                        for i in range(1,j): dem.append((b[i],b[(i+1)%j])); kind.append('W')
                cands=[[e for e in (Ea if kd=='E' else W) if gcd(e,x*y)==1] for (x,y),kd in zip(dem,kind)]
                sol=kuhn(cands)
                if sol is None: continue
                # assemble cycle
                if mode=='TU':
                    C=[b[0]]
                    for i in range(t): C.append(tc[i]); C.append(sol[i])
                    for i in range(1,j): C.append(b[i]); C.append(sol[t+i-1])
                    # last element is link bj->b1 ; for j==1 pad connects to b1 directly
                else:
                    C=[b[0],b[1]]; idx=0
                    if t>=1:
                        C.append(sol[0]); idx=1
                        for i in range(t): C.append(tc[i]); C.append(sol[idx]); idx+=1
                        # sol[idx-1] is end pad, which touches b[2%j]
                        if j>2: C.append(b[2])
                        # links (b_i,b_{i+1}) for i=2..j-1
                        for i in range(2,j):
                            C.append(sol[idx]); idx+=1
                            if i+1<j: C.append(b[i+1])
                    else:
                        for i in range(1,j):
                            C.append(sol[idx]); idx+=1
                            if i+1<j: C.append(b[i+1])
                if len(C)==2*m+1 and len(set(C))==len(C):
                    try:
                        if verify(C,Aset,2*m+1): return C,(mode,j,t)
                    except AssertionError: pass
    return None
def adversaries(n,rng):
    A0=[x for x in range(1,n+1) if x%2==0 or x%3==0]; units=[x for x in range(1,n+1) if x%6 in(1,5)]
    from sympy import factorint
    def rho(x):
        r=1.0
        for p in factorint(x):
            if p>=5: r*=1-1/p
        return r
    ur=sorted(units,key=rho)             # heavy-first
    q=n//6; NU=len(units)
    for _ in range(6):
        k=rng.choice([1,2,3,5,max(2,q//10),q//2,q,q+1,min(NU,q+q//3),NU])
        k=max(1,min(k,NU,f(n)))
        kind=rng.choice(['heavyU','multof5','randU','mult57'])
        if kind=='heavyU': U=ur[:k]
        elif kind=='multof5': U=([u for u in units if u%5==0]+ur)[:k]
        elif kind=='mult57': U=([u for u in units if u%5==0 or u%7==0]+ur)[:k]
        else: U=rng.sample(units,k)
        Us=set(U); pool=[x for x in A0]
        dk=rng.choice(['random','Tlight','powers','small','coprimeE','allT'])
        Dn=k-1
        T=[x for x in A0 if x%6==3]; E=[x for x in A0 if x%6 in(2,4)]
        if dk=='random': D=rng.sample(A0,Dn)
        elif dk=='Tlight': D=sorted(T,key=rho)[::-1][:Dn]; D+=rng.sample([x for x in A0 if x not in set(D)],Dn-len(D))
        elif dk=='allT': D=T[:Dn]+rng.sample([x for x in A0 if x not in set(T[:Dn])],max(0,Dn-len(T)))
        elif dk=='powers':
            pw=[x for x in A0 if x&(x-1)==0 or (x%2==0 and x//2>n//3 and all(x//2%p for p in range(2,int((x//2)**.5)+1))) or x in {3**i for i in range(12)}]
            D=pw[:Dn]+rng.sample([x for x in A0 if x not in set(pw[:Dn])],max(0,Dn-len(pw)))
        elif dk=='small': D=sorted(A0)[:Dn]
        else:
            U0=U[:max(1,min(len(U),20))]
            sc=sorted(E,key=lambda e:-sum(1 for u in U0 if gcd(e,u)==1)); D=sc[:Dn]
        D=set(D[:Dn])
        A=set(x for x in A0 if x not in D)|Us
        if len(A)!=f(n)+1: continue
        yield A,(k,kind,dk)
if __name__=="__main__":
    rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 0)
    ns=[int(x) for x in sys.argv[1].split(',')]
    tot=fail=0
    for n in ns:
        q=n//6
        for A,desc in adversaries(n,rng):
            ms=range(1,q+1) if n<=250 else sorted({1,2,3,q,q-1,q//2,q//3,rng.randint(1,q),rng.randint(1,q)})
            for m in ms:
                if m<1: continue
                tot+=1
                r=build(A,m,rng)
                if r is None:
                    fail+=1; print("FAIL",n,desc,"m=",m)
    print("tested",tot,"cases; heuristic failures",fail)
