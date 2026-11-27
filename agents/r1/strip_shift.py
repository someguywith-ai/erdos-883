# Sound box check for the 20 strip boxes via Shift Lemma (R1). Not in src; imports bulk module (runs its main once).
import sys, io, contextlib, numpy as np
sys.argv=['x','31','0.10','4.64e-6','200','0.05']; sys.path.insert(0,'/home/user/erdos883/src')
with contextlib.redirect_stdout(io.StringIO()):
    import certify_883_bulk as B
h=0.05; M=B.M
def margin(kl,rh,d,tpen,tcap,s_extra):
    j=kl  # bridges: all of lowest kl units
    bx,bw=B.cells(B.UV,B.UC,0,kl); tx,tw=B.cells(B.TV,B.TC,1-rh-tcap,1-rh)
    LB=[];W=[]
    if len(bx)>1:
        p=B.interleave_prod(bx); LB.append(np.maximum(0,3*p-d)+np.maximum(0,p-rh-tpen)); W.append(np.full(len(p),bw))
    if len(tx)>1:
        p=B.interleave_prod(tx); LB.append(np.maximum(0,2*p-d)); W.append(np.full(len(p),tw))
    LB=np.concatenate(LB);W=np.concatenate(W);o=np.argsort(LB);LB=LB[o];S=np.cumsum(W[o])
    return float(np.min(LB-S))-2/M
res=[]
for a in np.arange(0,1-1e-9,h):
    b=a; c=0.95
    kl,kh=a,a+h; rl,rh=b,min(b+h,kh,1.0); muh=c+h; d=kh-rl
    tpen=max(0,muh-kl); tcap=max(0,min(tpen,1-rh))
    s_b=h; s_T=max(0,tpen-(1-rh))   # extra bridges (k-kl<=h) ; extra T beyond capped window
    s=s_b+max(s_T,0)+h  # + h slack for the unmodelled pad/pairs and T-window ends
    m=margin(kl,rh,d,tpen,tcap,s)
    floor=min(3*0.25-d, 2*0.25-d)   # LB of any extra pair (rho>=1/2 each): link pair >=3/4-d, T pair >=1/2-d
    res.append((round(a,2),round(m,4),round(m-s,4),round(floor,3),s))
for r in res: print(r)
print("min margin-s over strip:",min(r[2] for r in res), " need >0 and floor >= s+c")
