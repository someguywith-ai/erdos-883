# G1 notes — asymptotic Props (RegimeSmallKappa, RegimeStrip, BoxCertificates, BoxSound)

## Session 1 (2026-11-24) — analysis
Key structural facts:
* Mid Sound cores are generic in the interval `I : Iv`; side hypotheses:
  - smallk_core (MidSoundK): IvConstsOK I, 4801 ≤ N1, **W = 4** (only to evaluate 2^(W-1)).
  - strip SCtx (MidSoundS3) / box BCtx (MidSoundB3): IvConstsOK I, **W ≤ 5** (only via
    partner_TU/UU -> thr34_ok), **N2 < P7** (rho5 ≥ 1/2), ModelValid I mdl.
* Mid framework = Uniform Lemma built in (all n ∈ [N1,N2] use u1 = 6/N1, fixed e).
* Below P7 the CRT model (Box.Qm/Fm with atoms ≥ 533 u1 / 799 u1) is a valid Mid.Model on any
  interval (no Zexc, certV ≤ rho5).
* Obstacles beyond: W = 6 for n ≥ 1616615 (strip/box cores need W ≤ 5); n ≥ P7: rho5 < 1/2
  vertices exist, valid models need Q(0) ≤ min rho -> 0, so cores' (ii)/(iii)/rho≥1/2 fail:
  needs Theorem Z2 (O3 Part B) — not formalized anywhere.

## Banked (session 1)
* `AsymSoundModel.lean`: table model `tabModel VL aU aT` (Qr/FmL), `tabModel_valid`: valid on any
  `Iv` with `0 < N1`, `N2 < P7`, given kernel checks `shapeChk VL`, `tabChk VL ix SP`, `SP = sigPairs`.
* `AsymSoundTab.lean`: coarse table VLc (73 entries, grid 1/200, masses rounded up 1e-9),
  `mdlA I := tabModel VLc (533 u1) (400 u1)`, `mdlA_valid`. Kernel checks cheap (~0.5 GB, 10 s).
  NOTE: exact `Box.VALS` by `decide +kernel` costs 8.1 GB RSS (insertionSort) — never do that.
* `AsymSoundK.lean`: `smallk_coreW` = F4's smallk_core with `1 ≤ W` instead of `W = 4`.
* `AsymSoundKTop.lean`: `ivA` (5 intervals covering [81578, P7): e = 256,512,1024,1024,8192;
  W = 5,5,5,6,6), `ivA_consts`, certs (M = 4), **`regimeSmallKappa_lt_P7`** PROVED, std axioms.
* `AsymSoundS.lean`: `stripSound_iv` = F5's midStripSound body for any interval (W ≤ 5).
* `AsymSoundSW.lean`: `thr_ivW`, `partner_TUW/UUW` (any W), `SCtxW` + copies of F5's strip_TU/UU0/UU,
  `stripSound_ivW` (any W). Compiles (2.5 min).
* Strip: ONE interval IS = [81578, 37182144], e = 2048 (¬Split 37182144 12), W = 6 passes ALL 1045
  sub-boxes with the coarse model (hints agents/g1/strip_hints_A.txt: Mb=Mt ∈ {6,8,12,25}).
  Cert modules: lean/Erdos883/AsymSoundCerts/AS01..AS19 (gen: agents/g1/gen_strip.py), ~3.5 s/sub-box.
  Top: AsymSoundStripTop.lean `regimeStrip_lt_P7_of (certs)`; final file AsymSoundStripFinal (todo).
* Strip cert build running: agents/g1/build_strip.sh (log agents/g1/build_strip.log), ~4 min/module.
  Then build AsymSoundStripFinal (`regimeStrip_lt_P7`) and AsymSoundFinal (tails + asymTop_of_tails).

## Remaining (exact statements in AsymSoundFinal.lean)
* RegimeSmallKappaTail / RegimeStripTail : the regimes for n ≥ P7. Mid machinery cannot reach them:
  any valid model needs Q(0) ≤ min ρ5 (→ 0 as n → ∞), so smallk (ii)/(iii) and SCtx.rho_half fail;
  needs a Lean Theorem Z2 (adaptive discard + tail list Θ with Rankin bounds, O3 Part B / U2).
  Also W, e unbounded (scaled form PlateauTail is proved, usable).
* BoxSound: same Z2 issue for n ≥ P7 (and its hypothesis ranges over ALL n ≥ nref per plateau).
  Below P7 it could reuse F6's B-core (W-generalised copy like SCtxW) + translation
  Box.buildExplicit ↔ Mid.buildExplicit (kh = 2 vs 2+u1 on row ia = 39) + VALS validity by proof
  (not kernel) + sideOK derived (0.1q ≥ e(n)+828 holds on all plateaus).
* (16:50) build_strip.sh was killed by the 30-min background limit after AS07; restarted with 2 h limit
  (lake skips finished modules).

## BoxCertificates cost assessment (no big build launched)
* `Box.Qm`/`Fm` read `Box.VALS` = mergeEq(insertionSort sigPairs): kernel evaluation of VALS alone
  took 68 s and **8.1 GB RSS** -> every box check would re-evaluate it unless VALS is replaced by a
  literal via a lemma `VALS = VALSlit` proved WITHOUT evaluating insertionSort (perm certificate +
  sortedness + mergeEq-uniqueness; perm check chunked, cf. tabChk memory 2.3 GB unchunked).
* P1's binding boxes need M = 400 at plateau 1 (gap 5.06 demands; M = 200 fails below 82,558).
  F1 found M = 400 kernel checks exceed 2.5 GB (reason for M >= 12 hints in mid certs).
* Count: 5 plateaus x 12,161 boxes = 60,805 box checks (strip boxes are free: isStrip).

## STATUS at hand-back (session 1, 2026-11-24 ~18:30)
PROVED (std axioms [propext, Classical.choice, Quot.sound], no sorry/native_decide):
* `Erdos883.AsymSound.regimeSmallKappa_lt_P7` (AsymSoundKTop) — RegimeSmallKappa for n0 ≤ n < P7.
* `Erdos883.AsymSound.regimeStrip_lt_P7` (AsymSoundStripFinal; 19 cert modules AsymSoundCerts/AS01..19,
  1045 sub-boxes, ~4 min/module, peak anon ~0.6 GB).
* `Erdos883.AsymSound.asymTop_of_tails : RegimeSmallKappaTail → RegimeStripTail → BoxCertificates →
  BoxSound → AsymTop` (AsymSoundFinal), plus `regimeSmallKappa_of_tail`, `regimeStrip_of_tail`.
OPEN: RegimeSmallKappaTail, RegimeStripTail (n ≥ P7, need Theorem Z2), BoxCertificates, BoxSound.

BoxCertificates measurements:
* compiled eval, plateau 1 (K1, 81578, 256, 34): 200 sampled boxes all pass at M = 50; binding box
  (3/5, 0, 19/20) needs M = 400 (others tested: (12/20,1/20,19/20) M=50; tail plateau binding box M=50).
* kernel: ONE box (10,2,10) at M = 50 with the exact 452-value table (Mid evaluator, fastSlack) exceeded
  2.4 GB anon and was killed (~20 s). Box.VALS itself: 8.1 GB. => infeasible as is; needs
  (a) `VALS = literal` by proof (perm certificate, chunked), (b) precomputed cumulative tables so each
  quantile is comparisons only, (c) per-box checks split below 2.5 GB. Then ~60,805 box checks;
  rough guess 50–150 CPU-h (mid: 1.4 s/box at M = 12 with simpler tables).
