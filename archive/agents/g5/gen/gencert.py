#!/usr/bin/env python3
"""Generate the BoxCertificates kernel-certificate modules (G5).
Input: agents/g5/eval/kout/k{pi}.txt (compiled `keval kmin` output: hint per box, validated by the
compiled kernel checker `oneOK`).
Output (lean/Erdos883/):
  AsymBoxCertC{pi}A{ia:02d}B{blk}.lean : segment theorems (decide +kernel) + row theorems, rows
                                          5*blk .. 5*blk+4 of column ia
  AsymBoxCertC{pi}A{ia:02d}.lean       : column theorem
  AsymBoxCertC{pi}.lean                : boxCertAt for plateau pi
  AsymBoxCertAll.lean                  : BoxCertificates
usage: gencert.py [pi ...]  (default: all 5); --only pi ia blk  writes just one block module."""
import sys,os
OUT='/home/user/erdos883/lean/Erdos883/'
PL=[(81578,'256','34'),(187891,'512','34'),(1113959,'1024','34'),(1616615,'1024','66'),(7159295,'2048','66')]
SEG=5   # boxes per theorem at M=50
def load(pi):
    H={}
    for l in open(f'/home/user/erdos883/agents/g5/eval/kout/k{pi}.txt'):
        w=l.split()
        ia,ib,ic=int(w[2]),int(w[3]),int(w[4])
        if w[5]=='STRIP': H[(ia,ib,ic)]=None
        elif w[5]=='OK': H[(ia,ib,ic)]=(int(w[6]),w[7],int(w[8]),w[9]=='1')
        else: raise SystemExit(f'not OK: {l}')
    return H
def hint(h):
    if h is None: h=(50,'UU',0,False)
    return f"({h[0]}, Kind.{h[1]}, {h[2]}, {'true' if h[3] else 'false'})"
def segs_of_row(H,ia,ib):
    """split ic 0..19 into segments: M=50 boxes in runs of <= SEG, M>50 boxes alone"""
    segs=[];cur=[]
    for ic in range(20):
        h=H[(ia,ib,ic)]
        big = h is not None and h[0]>50
        if big:
            if cur: segs.append(cur); cur=[]
            segs.append([ic])
        else:
            cur.append(ic)
            if len(cur)==SEG: segs.append(cur); cur=[]
    if cur: segs.append(cur)
    return segs
def hdr(pi): 
    nref,e,thr=PL[pi]
    return nref,e,thr,f"KP{pi} {nref} {e} {thr} TU{pi} TT{pi}"
HEAVY=400
def heavy_mod(pi,ia,ib,k,sg,H,args):
    hs=", ".join(hint(H[(ia,ib,ic)]) for ic in sg)
    return f"""import Erdos883.AsymBoxCertP{pi}

/-! BoxCertificates (G5): the single heavy box `({ia}, {ib}, {sg[0]})/20` of plateau {pi} (`M = 400`;
~36 s, ~5.4 GB anonymous memory in the kernel — isolated so that it can be scheduled alone). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C{pi}

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s{ia:02d}_{ib:02d}_{k} : segOK {args} {ia} {ib} {sg[0]}
    [{hs}] = true := by
  decide +kernel

end Erdos883.AsymBoxCert.C{pi}
"""
def block(pi,ia,blk,H):
    nref,e,thr,args=hdr(pi)
    rows=[ib for ib in range(5*blk,5*blk+5) if ib<=min(ia,19)]
    heavy=[]
    for ib in rows:
        for k,sg in enumerate(segs_of_row(H,ia,ib)):
            h=H[(ia,ib,sg[0])]
            if h is not None and h[0]>=HEAVY:
                heavy.append((ib,k,sg))
                open(OUT+f'AsymBoxCertC{pi}A{ia:02d}H{ib:02d}.lean','w').write(heavy_mod(pi,ia,ib,k,sg,H,args))
    himps="".join(f"import Erdos883.AsymBoxCertC{pi}A{ia:02d}H{ib:02d}\n" for ib,_,_ in heavy)
    L=[f"""import Erdos883.AsymBoxCertP{pi}
import Erdos883.AsymBoxCertS
{himps}
/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau {pi} (`nref = {nref}`), column
`ia = {ia}`, rows `ib = {rows[0]}..{rows[-1]}`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C{pi}

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert
"""]
    for ib in rows:
        segs=segs_of_row(H,ia,ib)
        for k,sg in enumerate(segs):
            hs=", ".join(hint(H[(ia,ib,ic)]) for ic in sg)
            h0=H[(ia,ib,sg[0])]
            if h0 is not None and h0[0]>=HEAVY: continue
            L.append(f"theorem s{ia:02d}_{ib:02d}_{k} : segOK {args} {ia} {ib} {sg[0]}\n    [{hs}] = true := by\n  decide +kernel\n")
        # row theorem
        cuts=[sg[0] for sg in segs[1:]]
        conds=[]
        lo=0
        for k,sg in enumerate(segs):
            a,b=sg[0],sg[-1]+1
            conds.append(f"({a} ≤ ic ∧ ic < {b})")
        alts=" ∨ ".join(conds)
        pats=" | ".join("h" for _ in segs)
        body="\n".join(f"  · exact segOK_sound rfl rfl plat{pi}_ok s{ia:02d}_{ib:02d}_{k} (n := {len(sg)}) rfl ic h.1 (by omega)" for k,sg in enumerate(segs))
        if len(segs)==1:
            body=f"  exact segOK_sound rfl rfl plat{pi}_ok s{ia:02d}_{ib:02d}_0 (n := {len(segs[0])}) rfl ic h.1 (by omega)"
            L.append(f"theorem r{ia:02d}_{ib:02d} : ∀ ic, ic ≤ 19 → BoxP KP{pi} {nref} {e} {thr} (gbox {ia} {ib} ic) := by\n  intro ic hic\n  have h : 0 ≤ ic ∧ ic < 20 := ⟨Nat.zero_le _, by omega⟩\n{body}\n")
        else:
            L.append(f"theorem r{ia:02d}_{ib:02d} : ∀ ic, ic ≤ 19 → BoxP KP{pi} {nref} {e} {thr} (gbox {ia} {ib} ic) := by\n  intro ic hic\n  rcases (show {alts} by omega) with {pats}\n{body}\n")
    L.append(f"end Erdos883.AsymBoxCert.C{pi}\n")
    return "\n".join(L)
def nblk(ia): return (min(ia,19))//5+1
def column(pi,ia):
    nref,e,thr,args=hdr(pi)
    imps="\n".join(f"import Erdos883.AsymBoxCertC{pi}A{ia:02d}B{b}" for b in range(nblk(ia)))
    rows=", ".join(f"r{ia:02d}_{ib:02d} ic h3" for ib in range(min(ia,19)+1))
    return f"""{imps}

/-! BoxCertificates (G5): plateau {pi}, column `ia = {ia}`. -/

namespace Erdos883.AsymBoxCert.C{pi}

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem col{ia:02d} : ∀ ib ic, ib ≤ {ia} → ib ≤ 19 → ic ≤ 19 →
    BoxP KP{pi} {nref} {e} {thr} (gbox {ia} ib ic) := by
  intro ib ic h1 h2 h3
  interval_cases ib
  exacts [{rows}]

end Erdos883.AsymBoxCert.C{pi}
"""
def plateau(pi):
    nref,e,thr,args=hdr(pi)
    imps="\n".join(f"import Erdos883.AsymBoxCertC{pi}A{ia:02d}" for ia in range(1,40))
    cols=", ".join(f"col{ia:02d} ib ic h3 h4 h5" for ia in range(1,40))
    return f"""{imps}

/-! BoxCertificates (G5): plateau {pi} (`nref = {nref}`) — every grid box. -/

namespace Erdos883.AsymBoxCert.C{pi}

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem cert : boxCertAt KP{pi} {nref} {e} {thr} MsB := by
  apply certAt_of
  intro ia ib ic hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  interval_cases ia
  exacts [{cols}]

end Erdos883.AsymBoxCert.C{pi}
"""
ALL="""import Erdos883.AsymBoxCertC0
import Erdos883.AsymBoxCertC1
import Erdos883.AsymBoxCertC2
import Erdos883.AsymBoxCertC3
import Erdos883.AsymBoxCertC4

/-! # `BoxCertificates` (G5): kernel-checked box certificates on the five plateaus. -/

namespace Erdos883.AsymBoxCert

open Erdos883.Asym

theorem boxCertificates_holds : BoxCertificates := by
  intro p hp
  simp only [plateaus, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact C0.cert
  · exact C1.cert
  · exact C2.cert
  · exact C3.cert
  · exact C4.cert

end Erdos883.AsymBoxCert
"""
if __name__=='__main__':
    a=sys.argv[1:]
    if a and a[0]=='--only':
        pi,ia,blk=map(int,a[1:4]); H=load(pi)
        open(OUT+f'AsymBoxCertC{pi}A{ia:02d}B{blk}.lean','w').write(block(pi,ia,blk,H)); sys.exit()
    pis=[int(x) for x in a] or [0,1,2,3,4]
    for pi in pis:
        H=load(pi)
        assert len(H)==12180
        for ia in range(1,40):
            for b in range(nblk(ia)):
                open(OUT+f'AsymBoxCertC{pi}A{ia:02d}B{b}.lean','w').write(block(pi,ia,b,H))
            open(OUT+f'AsymBoxCertC{pi}A{ia:02d}.lean','w').write(column(pi,ia))
        open(OUT+f'AsymBoxCertC{pi}.lean','w').write(plateau(pi))
    if not a: open(OUT+'AsymBoxCertAll.lean','w').write(ALL)
