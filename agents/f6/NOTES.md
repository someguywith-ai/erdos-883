# F6 notes — proving MidBoxSound

## Plan (math)
Real split per model option (j grid, t = muh - j, J = floor(j q)):
- TU (model t ≥ NMIN > 0): if m ≤ t q: (j_act,t_act) = (1, m) [real list = T framed only, ends τd,u*];
  else j_act = min(m-1, k, J+2) ≥ 3, t_act = m+1-j_act ∈ [2, min(|T_A|, tq+1)];
  bridge NB = j_act-1 ≤ jq+1 (cell_bridge2, M ≥ 12 ≥ 3), T-link loss ≤ 1 (s = 1).
- UU (model t > 0): if m ≤ tq+1: (2, m-1) [T framed only, ends u',u*]; else j_act = min(m,k,J+3) ≥ 4.
- UU0 (model t = 0): m ≤ jq ≤ kl q ≤ k. If m+1 ≤ k: uu0Strat. If m = k: NEW uu1Strat (t=1, τ any T_A,
  bridges = uu0 layout); 2 connectors inserted (Shift), LB ≥ q(1/2-dE)-e ≥ q/5 - e (tight rule: j ≥ kl-2u),
  sideOK gives q/5 - e - 1 ≥ 2; base = framed list minus first pair (DGood monotone).
- nb = j always (grid j multiple of 1/240 > 3u1).
- d > 2 only in box (39,0,·): connector bound via conn_box handles min(d,2) (demand_lb_e with δ = d).

## Files / progress
- [DONE, built] MidSoundB1: phiX (box link LB with T-link term), bItemsG, bsegG_eq/bseg0G_eq, bxTail (tail of
  Mid.buildExplicit with nb = j), bx_guards (buildExplicit = some b ⇒ guards ∧ bxTail = some b),
  bx_BF_eq (TU/UU t>0 canonical psBF form), bx_UU0_eq, bxTail_TU0 (TU with t=0 is none).
- [DONE, built] MidSoundB2: dgood_mono, core_BF1 (bridge N ≤ Lq+1, Mb ≥ 3 via cell_bridge2), core_TF (T-only real list).
- [DONE, built] MidSoundB3: BCtx (box instance context), bridge_H1/T_H1 (anchored windows), demand_box (err e+1).
- next: B4 box_TU, B5 box_UU, B6 box_UU0 (+uu1Strat), B7 unpack BoxPasses + assembly.
- [drafted] B4 box_TU, B5 box_UU, B6 box_UU0 (+uu1Strat, tight m = k case), B7 midBoxSound assembly
  (grid_j: j ∈ (1/240)ℤ via Int20; BCtx built as in S8). Fixing compile errors (B4 ~6 min elab).

## STATUS: DONE
`Erdos883.MidSound.midBoxSound : Erdos883.Mid.MidBoxSound` PROVED (lean/Erdos883/MidSoundB7.lean),
#print axioms = [propext, Classical.choice, Quot.sound]; MidSoundB1–B7 (2038 lines), no sorry/native_decide/axiom.
Built module by module (lake build Erdos883.MidSoundB7). No existing file changed.
Findings (none falsifies the Prop):
 - The real T-link term costs ≤ 1 demand (t_real ≤ t q + 1); absorbed: core lemmas run with err = e, the
   real list has err e+1, Δ = 20 left (RES=16 + C0=6 hedges vs E=1).
 - Tight extras for TU (T exhausted) and UU t>0 (units exhausted) are absorbed by the bridge Cell Lemma with
   N ≤ Lq+1 (cell_bridge2, needs M ≥ 3; box M ≥ 12) — no Shift insertion needed there.
 - Only UU0 with m = k needs the Shift Lemma (2 connectors, tight rule 1/2-dE ≥ 1/5, sideOK ⇒ q/5-e-1 ≥ 23);
   a new strategy uu1Strat (t=1, bridges in the UU0 framed layout) is used (uuStrat's layout does not match).
 - Small m (real bridge too short): TU uses (j,t)=(1,m) when m ≤ tq, UU uses (2,m-1) when m ≤ tq+1
   (real list = framed T block only, ends dominate model ends since rs ≥ bend).
 - nb = 0 branch excluded by grid_j (j ∈ (1/240)ℤ, 3u1 < 1/240); d > 2 (box (39,0,·)) handled by
   demand_lb_e/conn_box with min(d,2); the other tight rule (3/4-dE-dS) is not needed.
