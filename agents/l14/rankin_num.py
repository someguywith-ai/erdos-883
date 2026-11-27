# float exploration only (not proof): Rankin products with integer alpha
import math
def primes(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
PR=primes(2_000_000)
def logPi(alpha,lo):
    t=0.0
    for p in PR:
        if p<lo: continue
        g=(p/(p-1))**alpha-1
        t+=math.log1p(g/p)
    # tail beyond 2e6 ~ alpha * sum 1/p^2 ~ alpha/(X ln X)
    X=PR[-1]; t+=alpha/(X*math.log(X))
    return t
for a in (68,69,70):
    print('B(1/2,%d)='%a, math.exp(a*math.log(0.5)+logPi(a,5)))
for a in (189,190,191):
    print('eps_tail alpha=%d:'%a, math.exp(a*math.log(0.9)+logPi(a,32)))
