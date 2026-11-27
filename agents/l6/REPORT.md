# L6 report: kernel-verified finite criterion cnCheck

(The lead transcribed this from L6's hand-back, because subagent .md writes were refused.)

**Result.** `Erdos883.Cn.mainConjectureUpTo_500 : MainConjectureUpTo 500` (lean/Erdos883/CnMain.lean).
- No sorry or native_decide.
- Axioms: propext, Classical.choice, Quot.sound only. The lead re-verified this and confirmed the type matches Defs.MainConjectureUpTo.
- n <= 53 uses L2's mainConjectureUpTo_53. 54 <= n <= 500 uses one certificate module per n (Erdos883/CnCerts/N0054..N0500).

**Theorems (namespace Erdos883.Cn).**
- cnCheck_sound: cnCheck n C = true -> for all A ⊆ Icc 1 n with f n < |A|, and all 1 <= m <= n/6, Supplies A m.
- statement_of_cnCheck: the same hypothesis gives HasCycle A (2m+1).
- statement_of_parts2: the split checks used by the certificates.
- upTo_succ, and mainConjectureUpTo_500.

**Criterion.** More conservative than P2's mode E.
- Separable pool bounds: |C| - hc(C,u) - hc(C,v) - deletions, using 1D suffix-max tables (ev, tt, eu, nu, et).
- Forced vertices by counting.
- No family C (so L5's family-C gap does not apply), no m-ranges, no coarse grouping.
- Leaf boxes [D0,D1]x[r0,r1] per m.
- The rank order is supplied by the certificate; any order is sound.
- The C prototype passes for every n in [6,600], and in spot checks at n=700 and 1000.

**Proof.**
- Rank domination via sublist_getElem_mem_drop.
- Tables checked by checkSufB.
- exists_coprime for forced vertices.
- A generic demand bound, modelF_le.
- L6's own Lemma G (lemmaGStatement_cn), then hasCycle_of_supplies.

**Files.**
- Lean: CnBasic, CnModel, CnShapes (exists_TU, exists_UU), CnCheck, CnCerts/N0054..N0600 (501-600 are generated but not yet built), CnMain.
- Scripts: scripts/cn_proto.c, cn_gen.c, cn_build.sh, cn_main.py.
- Logs: agents/l6/build_log.txt, gen_*.txt.

**Performance.** Per n: about 3 s at n=54, 13 s at 200, 45 s at 400, 64 s at 500. Peak memory about 2.5 GB. Cost grows like n^2.5.

**Import clash.** Erdos883.Lists and Erdos883.TreeCert both define Erdos883.Good, so no module can import both Bridge/Domination and UpToN53. Needs a rename before results can be unified.

## Addendum: extension to 600
- `mainConjectureUpTo_600` is proved (CnMain.lean). The lead verified it: standard axioms; type = MainConjectureUpTo 600.
- It uses L7's lift lemmas through CnLift.lean (upTo_succ_nonunit, upTo_succ_top, upTo_succ_prime) and CnTop.lean (statement_one_m).
- Only 36 certificates were needed for 501-600: 19 full (composite n coprime to 6) and 17 top-m (6|n). About 35 min.
- Extend with: LIFT=1 scripts/cn_gen 601 N Erdos883/CnCerts; scripts/cn_build.sh 601 N; python3 scripts/cn_main.py N 500 600; lake build Erdos883.CnMain.
- Design note on m-range boxes: about 400-600 lines of Lean. A C experiment shows no gain with a naive cover, so it is not recommended. The better target is the kernel cost per leaf.
