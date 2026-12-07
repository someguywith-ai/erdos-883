# W2(n) = max over a,b<=n of omega(rad_{>=5}(ab)) = max |A|+|B|, A,B disjoint sets of primes>=5, prod A<=n, prod B<=n
# (WLOG disjoint: B\A has smaller product and same union).  Using smallest primes is optimal for max cardinality.
import sys
from functools import lru_cache
PR=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
def W2(n):
    best=0
    def rec(i,pa,pb,cnt):
        nonlocal best
        best=max(best,cnt)
        if i==len(PR): return
        # bound: remaining primes can add at most ... prune crude
        p=PR[i]
        if pa*p<=n: rec(i+1,pa*p,pb,cnt+1)
        if pb*p<=n: rec(i+1,pa,pb*p,cnt+1)
        if cnt+ (len(PR)-i-1) > best and False: pass
        rec(i+1,pa,pb,cnt) if (pa*p>n and pb*p>n) else None
    rec(0,1,1,0)
    return best
def W(n):
    pr=1;w=0
    for p in PR:
        if pr*p<=n: pr*=p;w+=1
        else: break
    return w
if __name__=='__main__':
    prev=None
    for n in list(range(5000,3*10**6,1)) if False else []:
        pass
    # breakpoints: scan geometric
    import bisect
    pts=sorted(set([int(1000*1.01**k) for k in range(0,1500) if 1000*1.01**k<3e9]))
    last=None
    for n in pts:
        w2=W2(n)
        if w2!=last: print(n,'W=',W(n),'W2=',w2,'2^W2=',2**w2,'4^W=',4**W(n)); last=w2
