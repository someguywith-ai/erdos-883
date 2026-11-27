import sys; sys.argv=['x']
from bulk_indep import *
h=F(1,20); worst=None; n=0
for i in range(32,40):   # kappa_lo >= 1.6
    kl=i*h
    for l in range(0,20):
        for c in range(20):
            kh=kl+h; rl=l*h; rh=min(rl+h,kh,F(1)); muh=c*h+h
            d=kh-rl; dE=min(d,F(2)); dS=min(d-dE,F(1))
            m=marg(kl,rh,dE,dS,muh,muh,'left')   # j=muh, t=0 (all bridges)
            n+=1
            if worst is None or m<worst[0]: worst=(m,(i,l,c))
print("boxes kappa_lo>=1.6:",n,"worst t=0 margin",worst[0],float(worst[0]),worst[1])
