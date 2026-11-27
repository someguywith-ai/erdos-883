import itertools, sys
P=[]
x=5
while len(P)<40:
    if all(x%d for d in range(2,int(x**.5)+1)): P.append(x)
    x+=1
def W(n):
    p=1;w=0
    while p*P[w]<=n: p*=P[w]; w+=1
    return w
def W2code(n):
    best=0
    def rec(idx,prod,cnt,used):
        nonlocal best
        p2=1;c2=0
        for i in range(40):
            if i in used: continue
            if p2*P[i]<=n: p2*=P[i]; c2+=1
            else: break
        best=max(best,cnt+c2)
        for i in range(idx,20):
            if prod*P[i]>n: break
            rec(i+1,prod*P[i],cnt+1,used|{i})
    rec(0,1,0,frozenset())
    return best
def split(n,m):
    for mask in range(1<<m):
        a=1;b=1
        for i in range(m):
            if mask>>i&1: a*=P[i]
            else: b*=P[i]
        if a<=n and b<=n: return True
    return False
bad=0
import random
ns=list(range(1,3000))+random.sample(range(3000,2000000),3000)+[140316,82558,81578]
for n in ns:
    w2=W2code(n)
    if not (split(n,w2) and not split(n,w2+1)) and w2+1<=12: bad+=1; print("mismatch",n,w2)
print("checked",len(ns),"bad",bad, "W(140316)=",W(140316),"W2(140316)=",W2code(140316), "max W2 up to 2e6", W2code(2000000))
