#!/usr/bin/env python3
"""
R2: EXPLICIT-DEFECT Hall certification (replaces marg()+defect.py separate tests).
Usage: python3 cert_explicit.py P0 eta eps [cells] [h] [mode]   (mode: full|noTlink|noshift)

Everything the actual cycle needs is put into ONE Lemma-G list, with the defect edge and all forced vertices explicit.
Cycle shapes (t = T-block size, j = #bridges, t+j = m+1):
 TU : u* -(defect)- tau_def - e - tau - e ... tau_t - e_t - b_end ~~links~~ u*      (t>=1, j>=1)
      E-demands: t-1 connectors (tau_i,tau_{i+1}) + pad (tau_t, b_end);  link demands: j-1 consecutive pairs of the
      bridge path  b_end ... u*  (E u S u unused-T pool).
 UU : u* -(defect)- u' - e - tau_1 ... tau_t - e - b_end ~~links~~ u*      (t>=1, j>=2) ; for t=0: u' ~~links~~ u*
      E-demands: pad(u',tau_1), t-1 connectors, pad(tau_t,b_end)  (t+1 of them); link demands j-2 (t>=1) or j-1 (t=0).
Forced vertices: u* = max-rho unit of U_A (rho >= Q_U(kappa), any k-subset of units), tau_def or u' = ANY vertex satisfying
  the counting existence condition. Exchange (rank-shift) lemma: B = F u top(j-|F|) of V\\F has i-th largest >= (i+|F|)-th largest of V,
  so the free part is modelled by the window shifted by |F|/q mass (we shift by SH = 4/q, q = 355617/6).
Pair LB (q-units): E-demand 2*rho*rho' - dE ; link demand (3 rho rho' - dE - dS)^+ + (rho rho' - r - t)^+  (T-link pool; t counts tau_def).
Single forced items weigh 1/q in the sorted list.
"""
import numpy as np, sys
av=sys.argv[:]; mode=av[6] if len(av)>6 else 'full'
M_=av[4] if len(av)>4 else '200'; h_=av[5] if len(av)>5 else '0.05'
sys.argv=[av[0],av[1],av[2],av[3],M_,h_]
src=open('certify_883_bulk.py').read(); exec(src.split('def marg')[0])
Q0=355617/6.0; SH=0 if mode=='noshift' else 4.0/Q0; W1=1.0/Q0
TLINK = (mode!='noTlink')
def F(V,C,y):
    i=np.searchsorted(V,y,side='left'); return 0.0 if i==0 else float(C[i-1])
def iseq(x):            # heavy-first interleave sequence of values x (ascending cell values)
    n=len(x)
    if n==0: return np.zeros(0)
    seq=np.empty(n); seq[0::2]=x[::-1][:(n+1)//2]; seq[1::2]=x[:n//2]; return seq
def pairs(seq): return seq[:-1]*seq[1:]
def hall(items,SHIFT_EXTRA=0.0):
    # items: list of (LBarray, weightarray)
    LB=np.concatenate([a for a,_ in items]); W=np.concatenate([w for _,w in items])
    o=np.argsort(LB,kind='stable'); LB=LB[o]; S=np.cumsum(W[o]); return float(np.min(LB-S))-2/M
def Elb(p,dE): return 2*p-dE
def Llb(p,dE,dS,rh,t):
    v=np.maximum(0,3*p-dE-dS)
    if TLINK: v=v+np.maximum(0,p-rh-t)
    return v
def build(kind,kl,rh,dE,dS,muh,j,rs,x,y,orient):
    t=muh-j
    if t>1-rh+1e-12 or t<-1e-12: return None
    t=max(t,0.0)
    it=[]
    # --- bridges ---
    others_n = j-W1 if kind=='TU' else j-2*W1     # free bridges besides u*(and u')
    if kind=='TU' and j<W1: return None
    nb_free=max(others_n,0.0)
    if nb_free<3*W1: nb_free=0.0
    bx,bw=cells(UV,UC,kl-SH-nb_free,kl-SH) if nb_free>1e-12 else (np.zeros(0),0.0)
    # sequence of bridge path: [u*] + interior + [b_end]  (b_end = heaviest free bridge) ; u* heaviest of all
    if len(bx)>=2:
        o1=bx[-1]; inter=iseq(bx[:-1]); bpath=np.concatenate([[rs],inter,[o1]]); bend=o1
    elif len(bx)==1: bpath=np.array([rs,bx[0]]); bend=bx[0]
    else: bpath=np.array([rs]); bend=rs
    if kind=='UU' and t<=1e-12:      # t=0: u' ... u*  : path [y] + free + [u*]
        inter=iseq(bx) if len(bx)>0 else np.zeros(0)
        bpath=np.concatenate([[y],inter,[rs]]); bend=None
    pp=pairs(bpath) if len(bpath)>1 else np.zeros(0)
    # weights: the interior cells weigh bw each, the O(1) end links weigh W1
    if len(pp)>0:
        w=np.full(len(pp),bw if bw>0 else W1); w[0]=W1; w[-1]=W1 if len(pp)>1 else w[-1]
        it.append((Llb(pp,dE,dS,rh,t),w))
    # --- T block / E demands ---
    if t>1e-12:
        if kind=='TU':
            tx,tw=cells(TV,TC,1-rh-t-SH,1-rh-SH) # ranks 2..t of T_A  (tau_def removed)
            s=iseq(tx); s=s[::-1] if orient else s
            seq=np.concatenate([[x],s,[bend]])
        else:
            tx,tw=cells(TV,TC,1-rh-t-SH,1-rh-SH)
            s=iseq(tx); s=s[::-1] if orient else s
            seq=np.concatenate([[y],s,[bend]])
        pe=pairs(seq); w=np.full(len(pe),tw); w[0]=W1; w[-1]=W1
        it.append((Elb(pe,dE),w))
    elif kind=='TU': return None
    return it
def best_x(rs,rh):      # largest grid x with T-existence
    ok=[x for x in X if (rs-F(TV,TC,x))-rh>1e-9]; return max(ok) if ok else None
def best_y(kl,rs):
    ok=[y for y in X if kl-F(UV,UC,y)-2*(1-rs)>1e-9]; return max(ok) if ok else None
X=np.linspace(0.5,1.0,51)
def box_margin(kl,rh,dE,dS,muh,jlo,jhi,rs):
    x=best_x(rs,rh); y=best_y(kl,rs); res=[]
    for j in np.linspace(jlo,jhi,13):
        for kind,p in (('TU',x),('UU',y)):
            if p is None: continue
            if kind=='UU' and j<2/Q0: continue
            for orient in (0,1):
                it=build(kind,kl,rh,dE,dS,muh,j,rs,x if kind=='TU' else None,y if kind=='UU' else None,orient)
                if it is None: continue
                res.append((hall(it),kind,round(float(j),3)))
    return max(res) if res else (-9,None,None)
if __name__=='__main__':
    worst=(9,None); bad=[]; nb=0; kinds={'TU':0,'UU':0}; nostrip=0; strip=[]
    for a in np.arange(0,2-1e-9,h):
        kl=a;
        if kl<=1e-12: continue            # kappa<h: Theorem R / hand regime (same convention as defect.py)
        rs=Q(UV,UC,kl-1e-9)
        for b in np.arange(0,min(a+h,1)-1e-9,h):
            for c in np.arange(0,1-1e-9,h):
                kh=a+h; rl,rh=b,min(b+h,kh,1.0); muh=c+h; d=kh-rl; dE=min(d,2.0); dS=min(d-dE,1.0)
                jlo=max(0,muh-(1-rh)); jhi=min(kl,muh); nb+=1
                if jhi<jlo-1e-12: strip.append((a,b,c)); continue
                m,kd,jj=box_margin(kl,rh,dE,dS,muh,jlo,jhi,rs)
                if kd: kinds[kd]+=1
                if m<worst[0]: worst=(m,(round(a,3),round(b,3),round(c,3),kd,jj))
                if m<0: bad.append((round(a,3),round(b,3),round(c,3),round(m,3)))
    print(f"[{mode}] P0={P0} eta={eta} M={M} h={h}: {nb} boxes; feasible-grid worst margin {worst[0]:.4f} at {worst[1]}; failing {len(bad)}; winner kinds {kinds}")
    if bad: print("  failing sample:",bad[:15])
    # strip pointwise: rho_T=kappa, mu=1, D=0, j=kappa
    sw=(9,None)
    for k in np.arange(h/10,1+1e-9,h/10):
        rsk=Q(UV,UC,k-1e-9)
        m,kd,jj=box_margin(k,k,0,0,1.0,k,k,rsk)
        if m<sw[0]: sw=(m,(round(k,3),kd))
    print(f"  strip pointwise: worst margin {sw[0]:.4f} at {sw[1]}   ({len(strip)} strip boxes)")
