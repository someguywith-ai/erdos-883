# O1 independent: (i) W2(n) breakpoints from scratch, (ii) brute-force inclusion-exclusion error of coprime counts
import sys, random, math
from fractions import Fraction as F
def primes_upto(m):
    s=bytearray([1])*(m+1); s[0]=s[1]=0
    for i in range(2,int(m**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(m+1) if s[i]]
P5=[p for p in primes_upto(200) if p>=5]
def W(n):
    pr=1;w=0
    for p in P5:
        if pr*p<=n: pr*=p; w+=1
        else: break
    return w
def W2(n):
    # max |S| s.t. S (primes>=5) splits into A,B with prod A<=n, prod B<=n. Exhaustive over first 14 primes (enough below 1e9).
    best=0; ps=P5[:14]
    def rec(i,pa,pb,c):
        nonlocal best
        if c>best: best=c
        if i==len(ps) or c+len(ps)-i<=best: return
        p=ps[i]
        if pa*p<=n: rec(i+1,pa*p,pb,c+1)
        if pb*p<=n and pb!=pa: rec(i+1,pa,pb*p,c+1)
        elif pb*p<=n: rec(i+1,pa,pb*p,c+1)
        rec(i+1,pa,pb,c)
    rec(0,1,1,0); return best
def W2_brute(n):
    # literal definition: max over a,b<=n of omega_{>=5}(ab), restricted to squarefree 5-rough a,b built from small primes
    # (enumerate all 5-rough squarefree a<=n made of primes<=43 with omega>=2)
    cand=[1]
    for p in P5[:10]:
        cand+= [c*p for c in cand if c*p<=n]
    sets=[(c,frozenset(p for p in P5[:10] if c%p==0)) for c in cand]
    sets.sort(key=lambda t:-len(t[1])); top=[s for s in sets if len(s[1])>=max(0,W(n)-2)]
    return max(len(a|b) for _,a in top for _,b in top)
if __name__=='__main__':
    # breakpoints by bisection on monotone W2
    for target in (8,9,10,11):
        lo,hi=1,10**8
        while hi-lo>1:
            mid=(lo+hi)//2
            if W2(mid)>=target: hi=mid
            else: lo=mid
        print('first n with W2>=%d: %d  (W2(n-1)=%d, W2(n)=%d)'%(target,hi,W2(hi-1),W2(hi)))
    for n in (33648,33649,84590,85085,140317,187890,187891,1113958,1113959,7159294,7159295):
        print(n,'W',W(n),'2W',2*W(n),'W(n^2)',W(n*n),'W2',W2(n),'W2brute',W2_brute(n) if n<2e6 else '-')
    # brute-force incl-excl errors at n
    n=int(sys.argv[1]) if len(sys.argv)>1 else 100000
    random.seed(1)
    rad=[0]*(n+1)
    spf=list(range(n+1))
    for i in range(2,int(n**.5)+1):
        if spf[i]==i:
            for j in range(i*i,n+1,i):
                if spf[j]==j: spf[j]=i
    def pf5(x):
        s=set()
        while x>1:
            p=spf[x]; s.add(p); x//=p
        return {p for p in s if p>=5}
    # structured: products of smallest primes
    struct=[]
    for c in range(1,n+1):
        if c%2 and c%3 and len(pf5(c))>=W(n)-1: struct.append(c)
    pairs=[(random.randint(1,n),random.randint(1,n)) for _ in range(3000)]+[(random.choice(struct),random.choice(struct)) for _ in range(3000)]
    # precompute class membership arrays
    worst={'ev':-9,'E':-9,'T':-9,'ES':-9}; worstrel={'ev':-9,'E':-9,'T':-9,'ES':-9}
    coef={'ev':1,'E':F(2,3),'T':F(1,2),'ES':F(5,6)}
    dens={'ev':F(1,2),'E':F(1,3),'T':F(1,6),'ES':F(1,2)}
    for a,b in pairs:
        S=pf5(a)|pf5(b); w=len(S)
        rho=F(1)
        for p in S: rho*=F(p-1,p)
        Pm=1
        for p in S: Pm*=p
        cnt={'ev':0,'E':0,'T':0,'ES':0}
        # count via divisor sum exactly (Mobius) and verify against direct count on a subsample
        divs=[(1,1)]
        for p in S: divs+=[(d*p,-mu) for d,mu in divs]
        def cnt_res(mod,res):   # #{x<=n: x=res mod 6 ... } handled via mod set
            pass
        for key,ress in (('ev',(0,2,4)),('E',(2,4)),('T',(3,)),('ES',(0,2,4))):
            tot=0
            for d,mu in divs:
                # #{x<=n: d|x, x mod 6 in ress}; d coprime to 6
                c=0
                for r in ress:
                    # x=d*y, need d*y = r mod 6 -> y = r*dinv mod 6
                    dinv=pow(d,-1,6) if d%6 else None
                    y0=(r*dinv)%6
                    if y0==0: y0=6
                    c+= 0 if d*y0>n else (n//d - y0)//6+1
                tot+=mu*c
            err=dens[key]*n*rho - tot      # deficit vs main term
            worst[key]=max(worst[key],float(err/(2**w)))
            worstrel[key]=max(worstrel[key],float((err-coef[key]*2**w)))
    # direct-count verification of the Mobius counter on 200 pairs
    bad=0
    for a,b in pairs[:100]+pairs[3000:3100]:
        S=pf5(a)|pf5(b)
        direct=sum(1 for x in range(2,n+1,2) if all(x%p for p in S))
        divs=[(1,1)]
        for p in S: divs+=[(d*p,-mu) for d,mu in divs]
        mob=sum(mu*(n//(2*d)) for d,mu in divs)
        bad+= direct!=mob
    print('n',n,'pairs',len(pairs),'mobius-vs-direct mismatches',bad)
    print('max deficit/(2^w) by class:',worst)
    print('max (deficit - stated coef*2^w) (<=0 means stated bound holds):',worstrel)
