# T1: defect.py extended with U-U T-segment pads + Hall integration into marg().  Usage: python3 defect_uu.py P0 eta eps [variant]
# variant: 'code' (default: windows exactly as certify_883_bulk.marg) | 'lightT' (T-block = lightest t of T_A, mass [rh,rh+t])
import numpy as np, sys
VAR=sys.argv[4] if len(sys.argv)>4 else 'code'
sys.argv=[sys.argv[0]]+sys.argv[1:4]+["200","0.05"]
src=open('certify_883_bulk.py').read(); exec(src.split('def marg')[0])
def F(V,C,y):
    i=np.searchsorted(V,y,side='left'); return 0.0 if i==0 else float(C[i-1])
def marg(kl,rh,dE,dS,muh,j,extra=()):
    t=muh-j
    if t>1-rh+1e-12: return None
    bx,bw=cells(UV,UC,kl-j,kl)
    tx,tw=cells(TV,TC,*( (rh,rh+t) if VAR=='lightT' else (1-rh-t,1-rh)))
    LB=[];W=[]
    if len(bx)>1:
        p=interleave_prod(bx); LB.append(np.maximum(0,3*p-dE-dS)+np.maximum(0,p-rh-t)); W.append(np.full(len(p),bw))
    if len(tx)>1:
        p=interleave_prod(tx); LB.append(np.maximum(0,2*p-dE)); W.append(np.full(len(p),tw))
    if extra:
        LB.append(np.array([e[0] for e in extra])); W.append(np.array([e[1] for e in extra]))
    if not LB: return 9.9
    LB=np.concatenate(LB); W=np.concatenate(W); o=np.argsort(LB,kind='stable'); LB=LB[o]; S=np.cumsum(W[o])
    return float(np.min(LB-S))-2/M
h=0.05; Nn=355617; wq=6.0/Nn   # one demand = 1/q in q-units
X=np.linspace(0.5,1.0,26)
# ---- part 1: defect boxes, original vs with pads
b1log={}; worst0=(9,None); worst1=(9,None); fails0=[]; fails1=[]; uu_only=0; ybox={}; nbox=0
for a in np.arange(0,2-1e-9,h):
    kl=a; kh=a+h
    if kl<=1e-12: continue
    rs=Q(UV,UC,kl-1e-9); r2=Q(UV,UC,max(0,kl-0.01))
    for b in np.arange(0,min(kh,1)-1e-9,h):
        nbox+=1
        rl,rh=b,min(b+h,kh,1.0); d=kh-rl; dE=min(d,2.0); dS=min(d-dE,1.0)
        rt=Q(TV,TC,rh) if rh<1-1e-12 else 0.5     # lightest surviving tau (and lower bound for tau_t); rh=1 => T_A empty, t=0, pads not needed
        tnonempty = rh<1-1e-12
        bestTU=-9; bestUU=-9; bestUU1=-9; by=None
        for x in X:
            if (rs-F(TV,TC,x))-rh>1e-9:
                bestTU=max(bestTU,min(2*rs*x-dE,3*rs*r2-dE-dS,(rs-F(TV,TC,x))-rh))
        for y in X:
            ex=kl-F(UV,UC,y)-2*(1-rs)
            if ex>1e-9:
                base=min(3*rs*r2-d,3*y*r2-d,ex)
                bestUU=max(bestUU,base)
                p=base
                if tnonempty: p=min(base,2*y*rt-dE,2*rt*r2-dE)
                if p>bestUU1: bestUU1=p; by=y
        b0=max(bestTU,bestUU); b1=max(bestTU,bestUU1)   # option choice: TU needs no pads (pads for T-block are bulk demands there)
        ybox[(round(a,3),round(b,3))]=(by,bestUU1,bestTU,rt,dE)
        b1log[(round(float(a),3),round(float(b),3))]=b1
        if b0<worst0[0]: worst0=(b0,(round(a,2),round(b,2)))
        if b1<worst1[0]: worst1=(b1,(round(a,2),round(b,2)))
        if b0<=0: fails0.append((round(a,2),round(b,2)))
        if b1<=0: fails1.append((round(a,2),round(b,2)))
        if bestTU<=0 and bestUU>0: uu_only+=1
print(f"[{VAR}] P0={P0} eta={eta} eps={eps}: defect boxes {nbox}")
print(f"  ORIGINAL defect.py : worst min-LB {worst0[0]:.4f} at {worst0[1]}; failing {len(fails0)}")
print(f"  WITH U-U pads      : worst min-LB {worst1[0]:.4f} at {worst1[1]}; failing {len(fails1)} {fails1[:8]}")
lo=[(v,k) for k,v in ((k,b1v) for k,b1v in b1log.items()) if k[0]<1-1e-9]
hi=[(v,k) for k,v in b1log.items() if k[0]>=1-1e-9]
print(f"  split: kappa_lo<1 (t>=1 can be forced): boxes {len(lo)}, worst min-LB {min(lo)[0]:.4f} at {min(lo)[1]}, failing {sum(1 for v,k in lo if v<=0)}")
print(f"         kappa_lo>=1 (t=0 always feasible, pads not needed there): boxes {len(hi)}, failing-with-pads {sum(1 for v,k in hi if v<=0)}, min kappa failing {min([k[0] for v,k in hi if v<=0],default=None)}")
print(f"  boxes where only U-U (not T-U) option is available: {uu_only}")
# worst pad value over boxes where UU is the only viable option
mp=[(min(2*v[0]*v[3]-v[4],2*v[3]*Q(UV,UC,max(0,k[0]-0.01))-v[4]),k) for k,v in ybox.items() if v[0] is not None and v[2]<=0]
if mp: print("  UU-only boxes: worst pad LB",min(mp))
# ---- part 2: Hall integration: add 2 pad demands to marg on boxes where U-U is the chosen (best) option
bad0=[];bad1=[];w0=(9,None);w1=(9,None);nh=0;nuu=0
for a in np.arange(0,2-1e-9,h):
    for b in np.arange(0,min(a+h,1)-1e-9,h):
        key=(round(a,3),round(b,3)); info=ybox.get(key)
        for c in np.arange(0,1-1e-9,h):
            kl,kh=a,a+h; rl,rh=b,min(b+h,kh,1.0); muh=c+h
            d=kh-rl; dE=min(d,2.0); dS=min(d-dE,1.0)
            jlo=max(0,muh-(1-rh)); jhi=min(kl,muh); nh+=1
            if jhi<jlo-1e-12: continue
            js=np.linspace(jlo,jhi,13)
            m0=max((x for x in (marg(kl,rh,dE,dS,muh,j) for j in js) if x is not None),default=-9)
            if m0<w0[0]: w0=(m0,(round(a,3),round(b,3),round(c,3)))
            if m0<0: bad0.append((a,b,c))
            use=(info is not None and info[0] is not None and info[2]<=info[1])   # UU preferred option
            if not use: m1=m0
            else:
                y,_,_,rt,_=info; r3=Q(UV,UC,max(0,kl-0.01))
                ex=[(2*y*rt-dE,wq),(2*rt*r3-dE,wq)]
                # pessimistic: each j; extra demands only if t>=1
                vals=[]
                for j in js:
                    t=muh-j
                    vals.append(marg(kl,rh,dE,dS,muh,j,extra=ex if t>1e-12 else ()))
                m1=max((x for x in vals if x is not None),default=-9); nuu+=1
            if m1<w1[0]: w1=(m1,(round(a,3),round(b,3),round(c,3)))
            if m1<0: bad1.append((round(a,3),round(b,3),round(c,3)))
print(f"  HALL bulk boxes {nh}: baseline worst margin {w0[0]:.4f} at {w0[1]}, failing {len(bad0)}")
print(f"  HALL with +2 pad demands on {nuu} U-U-preferred boxes (weight 1/q each, q=n0/6): worst margin {w1[0]:.4f} at {w1[1]}, failing {len(bad1)} {bad1[:6]}")
