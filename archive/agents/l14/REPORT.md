# L14 report: asymptotic-certificate foundation (transcribed by the lead)

**Headline.** Asym.asymTop_of_remaining : RegimeSmallKappa -> RegimeStrip -> RegimeBoundary -> BoxCertificates -> BoxSound -> AsymTop.
- AsymTop := for all n >= 81578, StatementAt n (the faithful statement).
- Standard axioms; the lead verified it. 9 files, Asym*.lean, 2,692 lines. No sorry or axiom.

**Proved**
- CRT atom counting (L1 <= 799, kernel-checked over 512 thresholds; the T constant is in fact 400).
- General Rankin, with proved constants: f(1/2) <= 1.4828e-6 (alpha=69); tail 4.9324e-6 (alpha=190); eps = 6.4152e-6.
- rho-quantiles; Lemma C; Z1 ∪ Z2 empty below P7 = 37,182,145.
- The plateau cover, including the infinite tail.
- The reductions.

**Specification only (Prop definitions):**
- Cell Lemma: stated and tested on 100k random cases.
- BoxSound: includes the Uniform Lemma.
- BoxCertificates: AsymBox reproduces P1's gaps exactly via #eval.
- RegimeSmallKappa, RegimeStrip, RegimeBoundary.

**Findings**
1. ERRATUM. The manuscript (p4.tex) and STATE Update 8 claim the Rankin atom size does not change the margin. That is FALSE at n0 = 81,578: the gap flips from +5.056 to -7.69 at eps ≈ 6.1086e-6, while the true eps is 6.0834e-6 (0.4% slack).
   REPAIR (proved): Z1 ∪ Z2 = ∅ for n < P7, so the finite plateaus need eps = 0. The tail plateau re-run with eps = 1e-4 passes all 12,161 boxes (min gap 38,858.6).
2. f(1/2) <= 1.4513e-6 is not attainable with integer alpha; the best is 1.45158e-6. Not load-bearing.
3. Boundary points (kappa > 2, or rho_T > 1) lie in no box. This is still an OPEN gap, kept as the hypothesis RegimeBoundary; O6's sketch is unverified.
4. The box certificate needs a dedicated kernel checker; the naive version OOMs.

**Remaining:** about 10-15k lines. Largest items: BoxSound (3-5k), the strip (1.5-2.5k), Z2 for n >= P7 (1.5-2.5k), small kappa (0.8-1.5k), Cell Lemma (0.7-1.2k), the box checker (0.8-1.5k, plus 20-200 CPU-h).
