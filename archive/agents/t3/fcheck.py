# verify f(n)=n-#units: max |A| s.t. coprime graph G(A) (a~b iff gcd(a,b)=1) is bipartite, brute force small n
import itertools, math, sys
def bip(A):
    col={}
    adj={a:[b for b in A if b!=a and math.gcd(a,b)==1] for a in A}
    for s in A:
        if s in col: continue
        col[s]=0; st=[s]
        while st:
            v=st.pop()
            for w in adj[v]:
                if w not in col: col[w]=1-col[v]; st.append(w)
                elif col[w]==col[v]: return False
    return True
for n in range(4,23):
    N=sum(1 for x in range(1,n+1) if math.gcd(x,6)==1)
    best=0
    for mask in range(1<<n):
        s=bin(mask).count('1')
        if s<=best: continue
        A=[i+1 for i in range(n) if mask>>i&1]
        if bip(A): best=s
    print(n,"f_brute",best,"n-N",n-N,"OK" if best==n-N else "MISMATCH",flush=True)
