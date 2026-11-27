# G5 notes — BoxCertificates

## Phase 1: compiled evaluation of exact Box.boxCertAt
- eval/BoxEval.lean imports Erdos883.AsymSpec (uses `plateaus`, `boxes`, `options`, `buildExplicit`, `slackPv` directly).
- Build: `cd lean; lake env lean --root=<eval> -c eval/BoxEval.c eval/BoxEval.lean`; then compile all
  1128 closure .c files (list from lean/.lake/build/ir/Erdos883/AsymSpec.setup.json -> eval/cfiles.txt)
  with eval/compile.sh (deps -O1, Erdos883 -O3) into eval/obj/, link with leanc.
- ε question: plateauCover_holds (AsymMain) uses `zbound_small` for all n < P7=37,182,145 (K1 plateaus, n ≤ 7,159,294):
  Z1∪Z2 = ∅ and ρ5 ≥ 1/2 there, so ZBoundAt n ε c holds for ANY ε,c ≥ 0 (counts are 0). So K1.eps = 6.1e-6 is
  not a bound that needs proving; V7's sign flip at 6.1086e-6 only concerns slack margin. Tail: zbound_tail from
  rankinZ_proved/rankinHalf_proved (Ktail eps=1e-4, tail=1e-3) — theorems.
- Exe: eval/boxeval (link: `leanc -o boxeval BoxEval.o obj/*.o`, obj = 1129 closure objects incl. AsymSpec). ~86 MB RSS.
  /usr/bin/time absent -> agents/g5/tv.py (wall + maxrss of children).
- VALS has 452 entries (eval/lit.txt: VALS, cumL 2, cumL 1 as rational literals).
- Exact reproduction: P1's per-box gaps reproduced bit-exactly (e.g. box0 81901786997/6600000 at M200 TU4).
- Modes: `hint` (P1's (M,opt) exactly, ~0.7 s/box at M400), `ladder` (P1 option at M=50,100,200,400 first pass;
  fallback full Prop-order search; ~0.08 s/box) -> gives Phase-2 hints (small M) and witnesses.
- run1.sh: ladder over all 5 plateaus, chunks of 400 -> eval/out/p{pi}_{start}.txt (resumable, single worker).
  hints from P1 JSON: eval/mkhints.py -> hints_p{pi}.txt (index in Box.boxes order).
- NOTE: an early accidental duplicate "hint" driver overlapped the ladder run and corrupted out/p0_04800,
  p0_07600, p0_10400 (deleted; rerun run1.sh after it finishes — it is resumable).

## Phase 2 (in progress)
- BUILT (lake build <module>, std axioms only):
  * Erdos883/AsymBoxCertL.lean (gen/genlit.py + gen/AsymBoxCertL.head.lean): literals SIGlit(512), VALSlit(452),
    CUM2lit, CUM1lit (rationals as `q n d (Nat.succ_ne_zero _) rfl` — `by decide` autoParams cost 128 s/4 GB!),
    kernel checks sig_eq, cum2_eq, cum1_eq, adjOK_VALSlit, msort_eq (mergeEq (msortF 12 SIGlit) = VALSlit), SIGlit_pos.
    14 s, RSS 2.37 GB (anon 0.68 GB).
  * Erdos883/AsymBoxCertV.lean: VALS_eq : Box.VALS = VALSlit via gsum_unique (no insertionSort in kernel;
    direct `decide` of VALS = VALSlit costs 79 s / 8.2 GB RSS — rejected). 2 s.
- tv.py now also reports peak RssAnon of descendants.
- BUILT AsymBoxCertK (checker, v1: linear QmT/FmT), AsymBoxCertS (soundness: Qm_two/Qm_one via Qm_eq_Qr+Qr_cum,
  build_eqL, slack_of_fast, oneOK_sound, segOK_sound, mem_boxes, certAt_of).
  LESSON: never `unfold Box.Qm` / `unfold QmT` next to a different matcher: kernel reduces the matcher
  discriminant = evaluates Box.VALS (insertion sort) -> 60 s / 6 GB. Rewrite VALS only as opaque argument.
- PILOT v1 (linear tables): segOK of 4 boxes at M=50 (plateau 0, ia=12, ib=0, ic=15..18): 117 s, 11.7 GB anon (!).
  One box: 45 s / 4.6 GB. Breakdown: xy (51+51 FmG over 452-entry VALSlit) ~17 s, cells (QmT linear scan)
  ~25 s, items+fastSlack ~2 s. Kernel Rat op ~0.25 ms (microbench 5000 ops 1.2 s).
  => v2: binary search trees (QTree) for Qm (keys aU+cum per plateau) and gsum (keys = values, prefix sums).
- v2 BUILT: AsymBoxCertL (+QTree, pre, PRElit, TFlit, pre_sorted, vals_total), AsymBoxCertK (mdlF binary-search
  model, PlatOK, oneOK/segOK with trees), AsymBoxCertS (q_eq, QrT_find, gsum_pre, FmT_F, mdlL_eqF, oneOK_sound,
  segOK_sound, mem_boxes, certAt_of), AsymBoxCertP0..P4 (gen/genplat.py: KP{i}, TU{i}, TT{i}, plat{i}_ok; ~7 s each).
- PILOT v2: 4 boxes M=50 in one theorem: ~8 s, 1.28 GB anon; 1 box M=50: ~3 s, 0.45 GB anon;
  binding box (12,0,19) M=400: 36 s, 5.4 GB anon (needs set_option maxRecDepth 100000).
- eval/KEval.lean -> keval (build_keval.sh): COMPILED evaluation of the kernel checker oneOK itself
  (`kmin`: first passing hint, P1/ladder option first, then M=50,100,200,400 all options). 100 boxes in 0.35 s.
- Ladder stats (exact Box code): p1,p2 all 12161 at M=50; p0: 10957@50, 3@100, 1@400 (binding box), 3 chunks pending.

## PHASE 1 RESULT (complete)
All 5 plateaus x 12161 non-strip boxes PASS with the exact compiled Box.boxCertAt code (19 strip boxes each);
0 FAIL, 0 needing the fallback search. eval/out/p{pi}_*.txt. Min exact gaps (demands) = P1/L14 exactly:
 p0 5.056222 = 12134933/2400000 (3/5,0,19/20; M400 UU 3 1)   p1 564.521078 = 11064613129/19600000 (7/10,0,19/20 M400 UU 4 1)
 p2 5496.430715 = 15390006003/2800000   p3 8451.304270 = 4732730391/560000   p4 38858.608486 = 2284886179/58800 (Ktail)
Cheapest witness (ladder): M=50 for all boxes except p0: 3 boxes M=100 ((13,0,19),(15,1,19),(16,0,19)), 1 box M=400 ((12,0,19)).
eps question: plateauCover_holds uses zbound_small for n <= 7,159,294 < P7: Z1uZ2 = {} and rho5 >= 1/2 there, so
ZBoundAt n eps c holds for EVERY eps,c >= 0 (counts are 0). K1.eps = 6.1e-6 is a free nonneg parameter, not a Rankin
bound; the sign flip at 6.1086e-6 only measures margin (5.06 demands). Tail plateau: Rankin theorems (eps=1e-4).

## PHASE 2 RESULT
- keval kmin (compiled oneOK = the exact kernel checker) passes all 60805 boxes; hints eval/kout/k{pi}.txt
  (min fast gaps equal exact gaps).
- gen/gencert.py -> 645 block modules AsymBoxCertC{pi}A{ia}B{blk} (<=100 boxes, segments of 5 per theorem),
  1 heavy module AsymBoxCertC0A12H00 (M=400), 195 column modules, 5 plateau modules, AsymBoxCertAll
  (boxCertificates_holds : BoxCertificates). Generated, NOT built except pilots.
- Pilots built: C0A12B1 (100 boxes M=50): 206 s, peakAnon 1.74 GB, RSS 3.5 GB. C0A01B0 (40 boxes): 96 s, 1.62 GB.
  C0A01 (column glue): 2.6 s. M=100 box: ~6 s 0.8 GB. M=400 box: 36 s, 5.4 GB anon (build alone 3.8 GB).
  Plateau/All glue type-checked against axiom stand-ins (scratch file, deleted).
- Estimate: 60805 boxes x ~2.06 s = ~35 CPU-h (+~1 h lake overhead); 1 job ~36 h wall, 2 jobs ~18 h.
- Driver (not launched): agents/g5/drive_cert.sh [JOBS].
