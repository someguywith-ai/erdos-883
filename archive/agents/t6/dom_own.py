import random, numpy as np
n=1500;q=n/6
rho=np.ones(n+1)
for p in range(5,n+1):
    if all(p%d for d in range(2,int(p**.5)+1)): rho[p::p]*=1-1/p
units=[x for x in range(1,n+1) if x%2 and x%3]; Tv=list(range(3,n+1,6))
def il(x):
    x=sorted(x);m=len(x);s=[0]*m;s[0::2]=x[::-1][:(m+1)//2];s[1::2]=x[:m//2];return s
def pr(x):
    s=il(x);return [s[i]*s[i+1] for i in range(len(s)-1)]
def lst(Uv,Tv_,j,t,r,DE,DS):
    Uv=sorted(Uv);Tv_=sorted(Tv_)
    L=[]
    if j>=2: L+=[max(0,(n/2)*p-DE-DS)+max(0,len(Tv)*p-r-t) for p in pr(Uv[-j:])]
    if t>=2: L+=[(n/3)*p-DE for p in pr(Tv_[-t:])]
    return sorted(L)
random.seed(3);bad=0;tot=0
for _ in range(4000):
    k=random.randint(4,len(units)); r=random.randint(0,min(len(Tv)-2,k-1)); D=k-1-r
    DE=min(D,2*(n//6)) if random.random()<.7 else random.randint(0,D); DS=D-DE
    j=random.randint(2,min(k,40)); t=random.randint(2,min(len(Tv)-r,40))
    # actual A: random or adversarial
    uv=sorted(rho[x] for x in units)
    Ua=uv[:k] if random.random()<.5 else sorted(rho[x] for x in random.sample(units,k))
    tv=sorted(rho[x] for x in Tv)
    TA=tv[:len(tv)-r] if random.random()<.5 else sorted(random.sample(tv,len(tv)-r))  # delete highest r  vs random r
    act=lst(Ua,TA,j,t,r,DE,DS)
    mod=lst(uv[:k],tv[:len(tv)-r],j,t,r,DE,DS)
    tot+=1
    if any(a<m-1e-9 for a,m in zip(act,mod)): bad+=1
print('own domination test: tot',tot,'violations',bad)
