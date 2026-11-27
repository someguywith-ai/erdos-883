# F5 notes — proving MidStripSound

## Plan (decomposition)
- S1 `MidSoundS1.lean`: canonical form of `buildWindows` as segments (`segItems`), mass/units/runs of
  segments, `bBound` formulas in Cell-Lemma terms.
- S2 `MidSoundS2.lean`: bridge (B) for Mb ≥ 2 under N ≤ Lq; certificate ⇒ DGood for shapes B+F, B, F.
- S3 `MidSoundS3.lean`: real strategies (TU t≥1, UU t≥1, new UU0), real lists, GoodList.
- S4 `MidSoundS4.lean`: sub-box choice, unpack stripSubG, main theorem.

## Progress
- [S1 in progress] lean/Erdos883/MidSoundS1.lean compiles (no sorry): phiB, fpath, framedLBs_eq_range/flb,
  segItems (+split), massBelow_ps, seg_mass/seg_units/seg_runs, chainSorted, runsAt_ps, rv (orientation),
  bpathOf/bItemsOf/tItemsOf mirrors of buildWindows, buildWindows_unfold_TU/UU0 (rfl, NOT yet in file:
  they are in scratch; to be added), bItemsOf_eq, tItemsOf_fwd, tItemsOf_rev.
  Next: buildWindows canonical forms with cells -> bBound formulas.
Key insight: reversed T block = (segItems with path [bend]++iseq tx++[p]).reverse; runs/mass invariant.


- [DONE, built] MidSoundS1.lean: + bseg_eq, bseg0_eq, tseg_eq (canonical forms with cells), buildWindows_unfold_TU/UU0.
- [DONE, built] MidSoundS2.lean: bBound_two/bBound_one, mem_seg_fst, cell_bridge_ge2 (M ≥ 2, N ≤ Lq; M=2 proved
  directly), psBF/realT, core_BF (E=1, Δ=e+21), core_B (E=0, Δ=e+22), core_F (UU0, Δ=e+21).
- [in progress] MidSoundS3.lean: demand_phi, map_pairs_fwd/rev, goodList_of_base; next strip_TU / strip_UU / uu0Strat.

- [DONE, built] MidSoundS3.lean: demand_phi, map_pairs_fwd/rev, goodList_of_base, map_range_add, SCtx (instance
  context structure) + derived facts, bridge_H1, T_H1, rho_half.
- [DONE, built] MidSoundS4.lean: bw_TU_eq, monoShift, strip_TU (t ≥ 1; t = 1 via core_B + pad insertion).
- [DONE, built?] MidSoundS5.lean: uu0Strat (NEW UU0 strategy), bw_UU0_eq, strip_UU0.
- [compiling] MidSoundS6.lean: strip_UU (t ≥ 1).
- Next: MidSoundS7.lean: unpack stripSubG, sub-box choice, assemble midStripSound.
- [DONE, built] MidSoundS5 (strip_UU0, uu0Strat), MidSoundS6 (strip_UU).
- [compiling] MidSoundS7 (stripSubG_spec), MidSoundS8 (midStripSound main theorem).

## STATUS: DONE
`Erdos883.MidSound.midStripSound : Erdos883.Mid.MidStripSound` PROVED (lean/Erdos883/MidSoundS8.lean),
#print axioms = [propext, Classical.choice, Quot.sound]; no sorry / native_decide / axioms in MidSoundS1–S8
(2262 lines). Built module by module (lake build Erdos883.MidSoundS8).
Findings: F4's issues (1) Mb = 2 bridge (cell_bridge_ge2 under N ≤ Lq, real N ≤ k-1 ≤ kh q - 1) and
(3) UU0 shape (new uu0Strat) resolved; (2) t = 1 pad inserted with Δ = 22, I ≥ q(1/2 - d) - e ≥ 1 using
rho5_ge_half (needs N2 < P7, numeric check 120(1+e) ≤ 9 N1 per interval). Fallback t = 1 needs |T_A| ≥ 1,
obtained from the certified TU partner itself. No Prop found false.
