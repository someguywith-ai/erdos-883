#!/usr/bin/env python3
"""U2: EXACT count of units x<=N (gcd(x,6)=1) and of T-elements (odd multiples of 3) <= N with rho(x)<1/2,
by DFS over squarefree kernels K (set of primes >=5) with rho(K)<1/2, then counting numbers with support exactly K.
All arithmetic is integer/Fraction (rho<1/2  <=>  2*prod(p-1) < prod(p))."""
import sys
from fractions import Fraction as F
def primes_upto(m):
    s=bytearray([1])*(m+1); s[0]=s[1]=0
    for i in range(2,int(m**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(5,m+1) if s[i]]
def count_supported(lim, ps):
    """# of m<=lim (m>=1) whose prime factors all lie in ps"""
    if lim<1: return 0
    tot=1
    for i,p in enumerate(ps):
        pp=p
        while pp<=lim:
            tot+=count_supported(lim//pp, ps[i+1:]); pp*=p
    return tot
def run(N):
    P6=5*7*11*13*17*19
    PS=primes_upto(max(100,N//P6+1))
    res={'units':0,'T':0,'kernels':0,'minrho':None}
    kernels=[]
    def dfs(i,K,num,den,ps):   # rho(K)=num/den
        if len(ps)>=7 and 2*num<den:
            kernels.append((K,tuple(ps),F(num,den)))
        for j in range(i,len(PS)):
            p=PS[j]
            if K*p>N: break
            # prune: best achievable rho using primes p, next ones while product<=N
            n2,d2,K2=num,den,K; k=j
            while k<len(PS) and K2*PS[k]<=N:
                n2*=PS[k]-1; d2*=PS[k]; K2*=PS[k]; k+=1
            if 2*n2>=d2: break   # larger p only worse
            dfs(j+1,K*p,num*(p-1),den*p,ps+[p])
    dfs(0,1,1,1,[])
    U=0;T=0
    for K,ps,r in kernels:
        cu=count_supported(N//K, list(ps))
        ct=0; t3=3
        while t3*K<=N:
            ct+=count_supported(N//(t3*K), list(ps)); t3*=3
        U+=cu; T+=ct
    mr=min((r for _,_,r in kernels), default=None)
    return len(kernels),U,T,mr
if __name__=='__main__':
    eps2=1.4513e-6
    for N in [37182144,37182145,40000000,10**8,111546435,2*10**8,5*10**8,10**9,10**10,10**11]:
        nk,U,T,mr=run(N)
        cb=2*eps2*N
        print(f"N={N:>13,}  kernels={nk:>7}  units(rho<1/2)={U:>9}  T(rho<1/2)={T:>9}  c(1/2) true<= {U+T:>9}  Rankin 2*eps2*N={cb:12.1f}  ratio={((U+T)/cb if cb else 0):.4f}  min rho={float(mr) if mr else None}",flush=True)
