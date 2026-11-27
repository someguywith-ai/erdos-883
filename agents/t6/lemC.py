import sys, numpy as np, itertools
from fractions import Fraction as F
from bisect import bisect_left, bisect_right
n=int(sys.argv[1]); q=n/6
# factor via smallest prime sieve
spf=np.zeros(n+1,dtype=np.int64)
for i in range(2,n+1):
    if spf[i]==0:
        spf[i::i][spf[i::i]==0]=i
def cert(x):
    r31=1.0;big=1.0;y=x
    while y>1:
        p=int(spf[y])
        while y%p==0:y//=p
        if p>=5:
            if p<=31:r31*=1-1/p
            else: big*=1-1/p
    true=r31*big
    c=0.5 if big<0.9 else max(0.5,0.9*r31)
    assert c<=true+1e-12,(x,c,true)
    return c
U=[cert(x) for x in range(1,n+1) if x%2 and x%3]
T=[cert(x) for x in range(3,n+1,6)]
P=[5,7,11,13,17,19,23,29,31]
sig={}
for bits in itertools.product((0,1),repeat=9):
    d=1.0;r=1.0
    for p,b in zip(P,bits):
        if b:d*=1/p;r*=1-1/p
        else:d*=1-1/p
    v=max(.5,.9*r);sig[v]=sig.get(v,0)+d
vs=sorted(sig)
for name,L,tot,cc in (('U',U,2,533),('T',T,1,799)):
    L=np.sort(np.array(L)); a=6*6.1e-6+cc/q
    worst=1e9
    acc=a
    # F(y)=mass of values <= y  (atom at 1/2 included) ; check count(cert<=y) <= q F(y)
    Fy=a
    for v in vs:
        Fy+=tot*sig[v]
        cnt=np.searchsorted(L,v+1e-12,side='right')
        worst=min(worst,q*Fy-cnt)
    print(name,len(L),'min slack q*F(y)-count',worst,' min count<1/2:',np.sum(L<0.5-1e-12))
