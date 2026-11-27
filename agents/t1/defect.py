# Machine-checked Defect Lemma over the same (kappa, rho_T, delta_E, delta_S) boxes, P0/eta model as the bulk script.
# u* = lightest vertex of U (value Q_U(kappa_lo) pessimistically). F_U(y), F_T(y): model mass (q-units) with rho_cert < y
# (upper bounds on the true counts up to CRT error). Units sharing a prime with u: at most 2(1-rho(u)) q.
# Options (need ALL listed LBs > 0, in q-units; the T-link pool is ignored = pessimistic):
#  TU: tau in T_A, gcd(tau,u*)=1, rho(tau)>=x:  exists if (rho* - F_T(x)) - rho_T > 0   [T: q(1-share) - deleted - light-deficit]
#      pad  e0 in E_A coprime to u*tau:   2 rho* x - dE > 0
#      u*'s link to the 2nd-lightest bridge u2 (rho2):  3 rho* rho2 - dE - dS > 0
#  UU: u' in U coprime to u* with rho(u')>=y: exists if kappa - F_U(y) - 2(1-rho*) > 0
#      links of u* and u' to further bridges (rho2 = next lightest):  3 rho* rho2 - D > 0 and 3 y rho2 - D > 0
import numpy as np, sys
sys.argv=[sys.argv[0]]+sys.argv[1:4]+["50","0.05"]
src=open('certify_883_bulk.py').read(); exec(src.split('def marg')[0])
def F(V,C,y):  # mass with value < y
    i=np.searchsorted(V,y,side='left'); return 0.0 if i==0 else float(C[i-1])
h=0.05; worst=(9,None); fails=[]
X=np.linspace(0.5,1.0,26)
for a in np.arange(0,2-1e-9,h):
    kl=a; kh=a+h
    if kl<=1e-12: continue                      # k=1 / tiny k: Theorem 1 regime (u* alone, D tiny) handled separately
    rs=Q(UV,UC,kl-1e-9); r2=Q(UV,UC,max(0,kl-0.01))
    for b in np.arange(0,min(kh,1)-1e-9,h):
        rl,rh=b,min(b+h,kh,1.0); d=kh-rl; dE=min(d,2.0); dS=min(d-dE,1.0)
        best=-9
        for x in X:   # TU
            if (rs-F(TV,TC,x))-rh>1e-9:
                best=max(best,min(2*rs*x-dE, 3*rs*r2-dE-dS, (rs-F(TV,TC,x))-rh))
        for y in X:   # UU
            if kl-F(UV,UC,y)-2*(1-rs)>1e-9:
                best=max(best,min(3*rs*r2-d, 3*y*r2-d, kl-F(UV,UC,y)-2*(1-rs)))
        if best<worst[0]: worst=(best,(round(a,2),round(b,2)))
        if best<=0: fails.append((round(a,2),round(b,2),round(rs,3)))
print(f"Defect lemma (P0={P0}, eta={eta}): worst min-LB {worst[0]:.4f} q at (kappa,rho_T)={worst[1]}; failing boxes {len(fails)}")
if fails: print("  sample:",fails[:10])
