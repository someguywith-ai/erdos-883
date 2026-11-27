import sys; sys.argv=['x']
import bulk_indep as B
from fractions import Fraction as F
# literal "lightest t surviving T" window [rh, rh+t] variant, independent
def marg2(kl,rh,dE,dS,muh,j,mode='left'):
    t=muh-j
    if t>1-rh: return None
    bx=B.cellvals(B.UV,B.UC,kl-j,kl,mode); tx=B.cellvals(B.TV,B.TC,rh,rh+t,mode)
    pairs=[]
    if len(bx)>1:
        for p in B.inter(bx): pairs.append((max(0,3*p-dE-dS)+max(0,p-rh-t),j/B.M))
    if len(tx)>1:
        for p in B.inter(tx): pairs.append((max(0,2*p-dE),t/B.M))
    if not pairs: return F(99)
    pairs.sort(key=lambda z:z[0]); s=F(0); best=None
    for lb,w in pairs:
        s+=w; v=lb-s; best=v if best is None or v<best else best
    return best-F(2,B.M)
h=F(1,20); fails=[]; worst=None
cand=[(11,0,19),(19,0,18),(19,0,19),(18,0,18),(16,0,18),(17,0,19),(16,0,17)]
for i in range(0,40):
  for l in range(min(i,19)+1):
    for c in range(20):
      if not (6<=i<=22 and l<=2 and c>=16): continue   # region around reported failures (kappa~0.8-1.1, rho_T~0, mu high)
      kl=i*h; kh=kl+h; rl=l*h; rh=min(rl+h,kh,F(1)); muh=c*h+h
      d=kh-rl; dE=min(d,F(2)); dS=min(d-dE,F(1))
      jlo=max(F(0),muh-(1-rh)); jhi=min(kl,muh)
      if jhi<jlo: continue
      ms=[marg2(kl,rh,dE,dS,muh,jlo+(jhi-jlo)*q/12) for q in range(13)]; ms=[m for m in ms if m is not None]
      if not ms: continue
      m=max(ms)
      if worst is None or m<worst[0]: worst=(m,(i,l,c))
      if m<0: fails.append((i,l,c,float(m)))
print("lightT region scan: failing",len(fails),"worst",float(worst[0]),worst[1]); print(fails[:8])
