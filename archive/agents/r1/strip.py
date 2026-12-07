import numpy as np
h=0.05; out=[]
for a in np.arange(0,2-1e-9,h):
    for b in np.arange(0,min(a+h,1)-1e-9,h):
        for c in np.arange(0,1-1e-9,h):
            kl,kh=a,a+h; rl,rh=b,min(b+h,kh,1.0); muh=c+h
            d=kh-rl; jlo=max(0,muh-(1-rh)); jhi=min(kl,muh)
            if jhi<jlo-1e-12: out.append((round(a,2),round(b,2),round(c,2),round(d,3)))
print(len(out)); print(out); print("max d",max(o[3] for o in out))
