# G4 notes — BoxTailTU / BoxTailUU / BoxTailUU0 (n ≥ P7 box cores)

## Plan (session 1)
Architecture (new files lean/Erdos883/AsymBoxT*.lean):
* T1: generic finish `finChain`: real chain b (kept sockets ∉ Xbad, distinct), demands = demand A b tE blk,
  |blk| ≤ tq+1+sb; core list c (DGood (q nd + 21) on (range mc).map c scaled); base positions map
  injectively (g) into core with Λ̃ d = c (g d); inserted positions Λ̃ ≥ 1/5 (#≤Sins); tail via tail_good.
  Count: Sins + sb ≤ 2|X| + 3, tail ≤ 2L, L + |X| ≤ Rcnt(1/2) ≤ cR n.
* kept windows: A' = A \ X; window H1 anchored at ORIGINAL position via rk_offset (X below kept).
* core lemmas = F6/G3 C4–C6 proofs with ρ̃ (rhoT, zwinT), A' strategies, conclusion = DGood of core list.
* overflow = insertion of s extras into core chain (TU: T after τd / U after w0; UU: T after u' / U after w0;
  UU0: s T's after u' → UU with t = s).  m_c = min(m, k'+⌊tq⌋, J+1+|T'|) for TU.

## Progress (session 1)
* DONE (compile, no sorry): AsymBoxT1 (Ak, kept_H1, demand_boxZ, LamZ, finChain), AsymBoxT2 (insF/preF,
  insTU_T/insTU_U/insUU_T/insUU_U + _b lemmas, lamZ_ins, finIns), AsymBoxT3 (BCtxZ helpers, bridgeZ_H1,
  TZ_H1, setup_top/setupTU/setupUU), AsymBoxT4 (coreTU_BF, coreTU_TF), AsymBoxT5 (coreUU_BF, coreUU_TF, coreUU0).
* Next: T6 top-level TU (case selection: m≤3 → TF; else BF with a=min(k',J+2), b=min(|T'|,⌊tq⌋+1);
  m+1 ≤ a+b no insertion; else units short → insTU_T; T short → insTU_U), T7 UU, T8 UU0, T9 final.
* BANKED (olean built): AsymBoxT6 (supTU/UU_(no)ins, extras, grid_le, lamZ_E/L_ge), AsymBoxT7
  (**boxTailTU_holds : BoxTailTU**, ~5 min compile). T8 (boxTailUU_holds, boxTailUU0_holds) fixing omega
  atom issues (kA (Ak n A) vs set k'; use explicit have h : X.card = (Xbad ..).card := rfl).
  Pitfall: `set` does not abstract hyps created later -> omega sees different atoms.

## *** DONE (session 1) ***
* AsymBoxT8 banked: boxTailUU_holds, boxTailUU0_holds. AsymBoxT9: `AsymBoxG.boxSound_holds : Asym.BoxSound`.
  #print axioms (all four) = [propext, Classical.choice, Quot.sound]. No sorry/native_decide/axiom. T1–T9 = 2,284 lines.
* AsymBoxT10.lean (NOT built: needs CnMainX.olean, currently absent/being rebuilt by driverx):
  `Erdos883.mainConjecture_of_certs (BoxCertificates) (MidBoxCerts) (MidStripCerts) (MidSmallKCerts) : MainConjecture`
  via MidFinal.erdos883_of_open + G2 regime theorems + F4/F5/F6 mid sound theorems + boxSound_holds.
  Build with `lake build Erdos883.AsymBoxT10` once CnMainX/Main are built.
