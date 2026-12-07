# T4 red-team / literature audit — Erdős #883 dossier

## 1. Statement fidelity and literature status

**Actual problem (Question 1 of #883, as quoted by several sources; erdosproblems.com itself was NOT reachable from this sandbox — host blocked — so wording is second-hand):**
G(A) is the *coprime* graph on A (a~b iff gcd(a,b)=1). Let T(n)=floor(n/2)+floor(n/3)-floor(n/6) (= #multiples of 2 or 3 in [1,n]).
Q1: for large n, if A⊆[1,n], |A|>T(n), must G(A) contain every odd cycle of length ≤ n/3+1?  Q2 (ii): Sárközy [Sa99] proved above T(n) G(A) contains K(1,l,l) with l ~ log n/loglog n.
Erdős–Sárközy, "On cycles in the coprime graph of integers", EJC 4(2) (1997) R8: above T(n) there is c>0 with all odd cycles C_{2l+1}, l≤cn (and a triangle).
Sources: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i2r8 ; https://primereboot.pages.dev/erdos/problem/883 ; https://www.erdosproblems.com/883 (not fetched).

**Status:** I could not read the live erdosproblems.com entry. Third-party material (search + GitHub READMEs) indicates Q1 (the n/3+1 range) is still listed as open there, while several UNREFEREED 2025-26 claims of a full solution exist:
- creelie/erdos-sar (Lean 4 + Mathlib, "Answer: yes", Zenodo 10.5281/zenodo.23152776; threshold n0 finite but NOT explicit; also a separate restricted theorem) https://github.com/creelie/erdos-sar
- wizardscurtain/erdos-883-ordered-weight-proof (computer-assisted, ordered Hall certificates, finite replay 4000..30000 + analytic tail; pending prize review; AI-assisted) https://github.com/wizardscurtain/erdos-883-ordered-weight-proof
- JSP-000734 prize PRs (TheJustinSunPrize/awards #451, #4972, #5021), Lean claims not independently checked.
I did not verify any of these. Verdict: **open on the canonical page as far as I can tell; the dossier's claim is exactly Q1 (not weaker, not stronger), and is at best a competing unrefereed claim — it is NOT new in the sense that others already claim the same result.** Our explicit n0=355,617 would be a distinguishing feature (the others report no explicit n0), but only if proved.

**Fidelity comparison**
- Range: odd cycles 2m+1 ≤ n/3+1 <=> m ≤ n/6. Dossier m ≤ floor(n/6) matches (for odd length L≤floor(n/3)+1 ⇔ L=2m+1, m≤floor(n/6)). Triangle = m=1 included.
- f(n): dossier threshold f(n)=T(n). I verified by ILP (fn_check.py) that for all 3≤n≤60 the max size of A with bipartite coprime graph equals T(n) exactly, so "f(n)" = problem's threshold, and WLOG |A|=T(n)+1 (subset) is legitimate.
- **ERROR in README.md**: it says "G(A), a~b iff gcd(a,b)>1" and "bipartite coprime-complement graph". The problem and the whole proof use a~b iff gcd(a,b)=1. Must be fixed (finding F1).

## 2. Logical audit — results (all code in this directory; run `python3 X.py`)

| check | script | result |
|---|---|---|
| Lemma 2 identity | lemma2_check.py | 290 random simple cycles of random coprime graphs: STATE.md/transcript-first formula |C|=2t+j-eTU+eUU is **false** (237/290 violations). Correct: |C|=2t+2j-eTU-eUU (0 violations; derivation: e=t+(eEU-eTU)/2, s=eSU/2, 2j=eEU+eTU+eSU+2eUU). The later DAG and all downstream use (t+j=m+1) use the correct form, so only a typo in STATE.md, but it is stated as "proved by hand". |
| rho(ab)>=rho(a)rho(b) direction | rho_check.py | 0 violations in 4000 random unit pairs. Direction is the SAFE one for a lower bound on coprime counts (shared primes counted once => product over union >= product of rhos). |
| inclusion-exclusion error ≤ 2^{omega} | rho_check.py | |#coprime evens − (n/2)rho(ab)| ≤ 0.47·2^{ω(ab)} observed; claim #{e∈E: d|e}=|E∩[1,n/d]| for d coprime to 6 verified exactly. |
| Shift Lemma, Lemma G (greedy SDR in sorted order, shared endpoints irrelevant since only candidate-set sizes are used), interleave-removal domination | lemma_tests.py | 0 violations in 20000 random cases each; I also re-proved Shift by hand (y_i is original: ≥ x_{i-s}... ; y_i is inserted: ≥ x_{i-s} ≥ i). |
| Cycle shape actually yields simple C_{2m+1} | construct_check.py | Built explicitly (TU-defect and UU-defect shapes, matching for connectors/pads/links, then verify distinct, ⊂A, gcd=1, length 2m+1) for n∈{60,…,2000}, adversaries: U = heaviest-prime units / multiples of 5,7 / random, with D = random / lightest-T / all-T / powers of 2 & 2p & 3^i / smallest / E-coprime-to-U; all m≤q for n≤250, sampled m (incl. q) beyond. ~1400 (A,m) cases, 0 failures after fixing my own assembly bug (first run failures were my code, not the theorem). Not a proof; no counterexample. |

Findings on the proof architecture (not contradicted numerically, but worth attention):
- Lemma G demands with shared endpoints: fine (set sizes only). Demand pools differ (E vs E∪S∪T-links) and are sorted jointly: fine.
- Bulk model omits the pad pair (tau_t, b_2) (one demand with LB 2ρρ'−D_E involving a bridge) and the closing link; costs ≤1 in each later position (shift lemma) provided its own LB>0; not shown explicitly for all boxes (low).
- "Tail mass at rho=1/2": vertices with true ρ<1/2 are *relabelled* ρ=1/2 in the bulk model; soundness relies on the separate Rankin/δ_D argument which is only sketched in prose (medium).
- Everything proof-critical is float numpy; adversary model "U=k lowest-ρ, D_E=min(D,2q)" is a *relaxation by domination*, valid only because LB depends on ρ alone — true, but any later refinement using exact prime sets breaks monotonicity.

## 3. Weaknesses ranked

1. HIGH — Novelty/status: result equals Q1; others claim it (Lean/Zenodo). Check against them before announcing; do not claim "solved" (no refereed confirmation either way).
2. HIGH — n<n0=355,617 only exhaustively checked n≤48 (T3). A 'for all large n' result without explicit-gap closure is exactly what the other claims also have.
3. MEDIUM — float arithmetic in P-Bulk/P-Defect/Theorem R (T2a/T2b pending).
4. MEDIUM — Tail (ρ<1/2) / δ_D adaptive-discard argument and diagonal-strip argument are prose sketches; Slack Lemma only lets you discard D vertices, D may be 0.
5. LOW — README graph definition wrong (gcd>1); STATE.md Lemma 2 formula wrong sign/coefficient (use 2t+2j−eTU−eUU). Fix both.
6. LOW — omitted pad pair in bulk model (see above).
