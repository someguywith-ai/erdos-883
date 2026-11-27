import random
random.seed(5)
def good(l):
    s=sorted(l); return all(s[i]>=i+1-1e-9 for i in range(len(s)))
viol=0; T=0
for trial in range(300000):
    Delta=random.randint(0,30)
    # core: x_(i) >= i+Delta
    nc=random.randint(0,25); core=[i+1+Delta+random.choice([0,0,random.randint(0,5)]) for i in range(nc)]
    # tail: tail-only good, size st
    st=random.randint(0,6); tail=sorted([random.randint(1,40) for _ in range(st)])
    tail=[max(t,i+1) for i,t in enumerate(tail)]   # make tail-only good (sorted_(i)>=i)
    si=random.randint(0,6)
    Imin=random.randint(0,40)
    ins=[Imin+random.randint(0,3) for _ in range(si)]
    if Delta>=si+st and (si==0 or Imin>=si+st):
        T+=1
        if not good(core+ins+tail): viol+=1; print("VIOL",Delta,core,ins,tail)
print("trials satisfying hypotheses",T,"violations",viol)
# sharpness: if Imin = si+st-1 can fail
core=[i+1+10 for i in range(20)]; ins=[1]*1; tail=[1]  # si=1,st=1, Imin=1<2
print("hyp (B) violated example good?",good(core+ins+tail))
# delta_D tests
def deltaD(rhos,D,cap=0.5):
    # largest delta<=cap with #{rho<delta}<=D
    s=sorted(rhos)
    if len(s)<=D or s[D]>=cap: return cap      # count(cap)<=D ... careful: count(delta)=#{rho<delta}
    # count(delta)<=D iff delta<=s[D] (the (D+1)-th smallest)
    return min(cap,s[D])
for t in range(20000):
    n=random.randint(0,12); rh=[random.choice([random.random()*0.5,0.5+random.random()*0.5]) for _ in range(n)]
    D=random.randint(0,5)
    d=deltaD(rh,D)
    cnt=lambda x:sum(1 for r in rh if r<x)
    assert d>0
    assert cnt(d)<=D
    if d<0.5:
        assert cnt(d+1e-9)>D     # D < c(delta) for delta slightly above delta_D
        # kept: rho>=d ; count(delta)>D for all delta>d
    # D=0 : delta_D = min(.5, min rho) >0 and discards nothing
    if D==0: assert cnt(d)==0
print("delta_D tests ok (incl D=0: delta_D=min(1/2,min rho)>0, nothing discarded)")
