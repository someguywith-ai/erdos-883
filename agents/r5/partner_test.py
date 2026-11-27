import numpy as np
n=10**6
rho=np.ones(n+1)
sieve=np.ones(n+1,bool)
for p in range(5,n+1):
    pass
# fast: multiply rho by (1-1/p) for primes p>=5
isp=np.ones(n+1,bool); isp[:2]=False
for i in range(2,int(n**.5)+1):
    if isp[i]: isp[i*i::i]=False
for p in np.nonzero(isp)[0]:
    if p>=5: rho[p::p]*=1-1/p
units=np.array([x for x in range(1,n+1) if x%2 and x%3])
T=np.array([x for x in range(3,n+1,6)])
ru=np.sort(rho[units]); rt=np.sort(rho[T])
print("units:",len(ru)," T:",len(rt))
for frac in (0.1,0.2,0.3,0.5,1.0):
    k=int(frac*len(ru)); sub=ru[:k]; print(f"U = lowest {frac:.0%} of units: median rho (partner of lightest in heavy/light interleave) = {np.median(sub):.3f}, max={sub.max():.3f}")
for r in (0.0,0.3,0.5):
    # adversary deletes heaviest r*|T|, T-block = remaining all
    k=int((1-r)*len(rt)); sub=rt[:k]; print(f"T_A = lowest {1-r:.0%} of T: median {np.median(sub):.3f}")
print("fraction of units with rho>=0.9:",(ru>=0.9).mean())
