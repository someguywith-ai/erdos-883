# P4 report: C(n) re-run with the Lemma D pad fix

(The lead transcribed this from P4's hand-back, because P4's own write was refused.)

**Result.** C(n) still passes on [6, 140316] with 0 failures after the fix.
- Mode E [6,3000]: 2995 of 2995 pass.
- Mode P [3001,140316]: 137,316 of 137,316 pass.

**The bug (found by L5).** In family C, UU shape, j0=2, w>=1, the pad used bridge rank klo, but the actual last bridge is guaranteed only rank b+1 = klo-1.
- Where: crit.c eval_diag (line 264) and eval_diag_coarse (line 293).
- Fix: padb = b+1 in that case.
- File: crit_fixed.c. Setting ORIGPAD=1 restores P2's original pad.
- Neighbouring cases are correct: UU with j0>=3, TU, families A/B, and the family-C T block.
- validate.py (model_diag) copies the wrong pad.
- q1chk.c is not affected (it checks pointwise), but it never audited Lemma D's box-level argument.

**Why it did not matter.** The production cover never accepted a box through UU with j0=2:
- famC_UU_j2 = 0 for every n.
- In mode E the affected case was tried 6,402 times (n <= 790); neither the old nor the fixed pad passed any of them.
- In mode P it was never tried.
- Every one of the 137,316 per-n lines matches P2's and Q1's logs field for field.

**Negative control (test/negctl.c).** The fix does bite when the case is enumerated directly. Boxes that pass with the old pad but fail with the fixed one:
- n=200: 6 (coarse) and 8 (exact).
- n=1000: 45 and 65.
- n=3000: 11 and 13.

**n0 overlap.** The overlap [81578, 140316] with the asymptotic certificate still holds.

**Runs.** About 2.1 h wall time, nice -n 10, two processes. Outputs are in out/.

**Caveats.** The rest of Lemma D rests on L5's Lean proof and P4's hand check. validate.py is unpatched.
