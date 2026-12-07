#!/usr/bin/env python3
"""S2 item 3 numeric check of the pessimistic-corner claim (model level, float): for sampled boxes and interior real points
(kappa,rho_T,mu) with rho_T<=kappa, evaluate the SAME option (kind,j,orient) of the box's best option at the point (corner parameters replaced
by the point's own: kl=kappa, rh=rho_T, d=kappa-rho_T, muh=mu, j kept, t=mu-j) and compare with the box margin.
If t=mu-j<0 (m below j) use j'=mu, t=0, UU shape.  usage: test_box.py n screen.json nbox npts"""
import sys, json, random
n=int(sys.argv[1]); scr=sys.argv[2]; nbox=int(sys.argv[3]); npts=int(sys.argv[4])
sys.argv=['x','float',str(n),'533','799','6.1e-6']
import cert_s2 as B
from fractions import Fraction as Fr
random.seed(11)
d=json.load(open(scr)); H=B.H
items=[(r[1][0][0],tuple(Fr(z) for z in b),r[1][0]) for b,r in d['explicit'] if r[0]=='ok' and r[1]]
items.sort(key=lambda t:t[0])
sel=items[:nbox//2]+random.sample(items[nbox//2:],nbox//2)
def pt_par(k,rt,mu):
    kl=k; rh=rt; dd=k-rt; dE=min(dd,Fr(2)); dS=min(dd-dE,Fr(1)); muh=mu
    jlo=max(Fr(0),muh-(1-rh)); jhi=min(kl,muh)
    rs=B.Q(B.UV,B.UC,B.cv(kl))
    return (kl,rh,dE,dS,muh,jlo,jhi,rs,B.best_x(rs,B.cv(rh)),B.best_y(B.cv(kl),rs)),jlo,jhi
fullviol=[0]; ex=[]
viol=0; tested=0; tneg=0; negviol=0; worst=1e9; wb=None
for m0,box,opt in sel:
    a,b,c=box
    mf,kind,jj,orient=opt
    par,_=B.explicit_candidates(box); js=B.linspace(par[5],par[6],13); j=js[jj]
    for _ in range(npts):
        k=a+H*Fr(random.randint(0,1000),1000); rt=b+(min(b+H,a+H,Fr(1))-b)*Fr(random.randint(0,1000),1000)
        if rt>k: rt=k
        mu=c+H*Fr(random.randint(1,1000),1000)
        p,jlo,jhi=pt_par(k,rt,mu)
        if jhi<jlo: continue          # strip regime handled separately
        t=mu-j
        if j<=k and 0<=t<=1-rt:
            v=B.eval_option(p,kind,j,orient); tested+=1
            if v is None: continue
            diff=float(v)-m0
            if diff<worst: worst=diff; wb=(box,float(k),float(rt),float(mu),kind,float(j))
            if diff< -1e-9: viol+=1
        else:
            tneg+=1
            jj2=mu if mu<=k else k
            best=None
            for kd in ('UU',):
                for o in (0,1):
                    v=B.eval_option(p,kd,jj2,o)
                    if v is not None and (best is None or v>best): best=v
            if best is None or float(best)<m0-1e-9:
                negviol+=1
                # full re-optimisation at the point
                fb=None
                for jx in B.linspace(jlo,jhi,13):
                    for kd in ('TU','UU'):
                        for o in (0,1):
                            v=B.eval_option(p,kd,jx,o)
                            if v is not None and (fb is None or v>fb): fb=v
                fullviol[0]+= (fb is None or float(fb)<m0-1e-9)
                if len(ex)<8: ex.append((str(box),float(k),float(rt),float(mu),float(j),m0,None if best is None else float(best),None if fb is None else float(fb)))
print(f'n={n}: same-option point tests {tested}, violations {viol}, worst (point-box) = {worst:.3e} at {wb}; t<0 or j>kappa cases {tneg}, UU(j=mu,t=0) below box margin in {negviol}')

print('full re-optimisation at point still below box margin:',fullviol[0]); [print(e) for e in ex]
