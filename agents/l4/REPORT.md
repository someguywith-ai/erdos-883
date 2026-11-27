# L4 report: pool-count (Legendre sieve) lemmas for mode P of C(n)

Files (no `sorry`, no `native_decide`; `decide +kernel` used only for small finite checks in SieveW):
- `lean/Erdos883/Sieve.lean`: inclusion–exclusion, error bounds, LEv/LT/LTT/LTU/X/Y lower bounds, ρ(ab) ≥ ρ(a)ρ(b)
- `lean/Erdos883/SieveW.lean` (imports Sieve): the ω ≤ W(n) and ω ≤ W2(n) bounds
- `agents/l4/AxiomsSieve.lean`: `#print axioms` for every main theorem. All of them use only [propext, Classical.choice, Quot.sound].
- `agents/l4/errcheck.py`, `agents/l4/w2check.py`: numeric sanity checks (see below)

Build: `lake build Erdos883.SieveW` (this also builds Sieve). It takes about 1 min once Mathlib deps are built. The new Mathlib deps
(Data.Nat.PrimeFin, BigOperators powerset, Order.Field.Rat, FieldSimp, IntervalCases, GCD.BigOperators, ...)
were built from source here (about 2100 jobs total). I did NOT add the modules to `Erdos883.lean`.

All quantities are in ℚ. Namespace `Erdos883.Sieve`.

## Definitions
- `Ev x := 2 ∣ x`, `Tc x := x % 6 = 3`, `Ec x := x % 6 = 2 ∨ x % 6 = 4`, `Uc x := x % 6 = 1 ∨ x % 6 = 5`
- `P5 Q := Q.primeFactors.filter (5 ≤ ·)`, `rho5 Q := ∏_{p ∈ P5 Q} (1 - 1/p)` (= crit.c `rhoAll`, which uses `primes5`),
  `omega5 Q := #(P5 Q)`
- `cnt n P S := #{x ∈ Icc 1 n | P x ∧ ∀ p ∈ S, ¬ p ∣ x}`, `cntDvd n P d := #{x ∈ Icc 1 n | P x ∧ d ∣ x}`

## Main theorems (Sieve.lean)
1. Core lemma (exact inclusion–exclusion), stated for any predicate P and any finset S of primes:
   `ie_count : (cnt n P S : ℚ) = ∑ T ∈ S.powerset, (-1)^|T| * cntDvd n P (∏ T)`.
   This is the Σ_{d|Q} μ(d)·# form, with Q = ∏S squarefree, d = ∏T and μ(d) = (-1)^|T|. I did not write it with Mathlib's
   `ArithmeticFunction.moebius`, to avoid a heavy import.
   Supporting results: `ie_indicator`, `alt_sum_inv` (∑ (-1)^|T| M/∏T = M·ρ(S)), `alt_sum_bound`
   (|∑ (-1)^|T| g T| ≤ (hi-lo)·2^{|S|-1} if every g T ∈ [lo,hi] and S ≠ ∅), `cnt_err_bound`, `cnt_P5_bound`.
   Exact per-divisor counts for d coprime to 6: `cntDvd_ev` (= ⌊n/2d⌋), `cntDvd_tc` (= ⌊n/3d⌋-⌊n/6d⌋),
   `cntDvd_ec` (= ⌊n/2d⌋-⌊n/6d⌋), `cntDvd_uc`. Per-divisor errors: `err_ev` ∈ [-1,0], `err_tc` ∈ [-1/2,1/2],
   `err_ec` ∈ [-2/3,2/3], `err_uc` ∈ [-2/3,2/3].
2. Two-sided error bounds (ω = omega5 Q):
   - `poolEv_err` (Q ≠ 0, gcd(Q,6)=1): |#{x≤n : Ev x ∧ Coprime x Q} − (n/2)ρ5(Q)| ≤ 2^ω/2
   - `poolT_err`  (Q ≠ 0, gcd(Q,6)=1): |#{x≤n : Tc x ∧ Coprime x Q} − (n/6)ρ5(Q)| ≤ 2^ω/2
   - `poolE_err`  (Q ≠ 0, Q odd; 3 | Q allowed): |#{x≤n : Ec x ∧ Coprime x Q} − (n/3)ρ5(Q)| ≤ (2/3)·2^ω
   - `poolU_err`  (Q ≠ 0): |#{x≤n : Uc x ∧ Coprime x Q} − (n/3)ρ5(Q)| ≤ (2/3)·2^ω
   These are exactly crit.c's constants: eEv = eT = 2^{W2-1} and eE = (2/3)2^{W2}. For Y(k), crit.c uses 2^W; the theorem
   proves the stronger (2/3)2^W. **No stated constant is false.** The ω=0 cases are included (bound 1/2 or 2/3).
   Key point: the 2^{ω-1} (not 2^ω) bound comes from pairing T with T∪{p}. Within a pair the two errors lie in an
   interval of width 1 (Ev, T) or 4/3 (E, U).
3. Lower bounds in crit.c's form. Here `ra ≤ ρ5(u)` and `rb ≤ ρ5(v)` (both ≥ 0) are the ρ of the rank-a and rank-b elements,
   and W ≥ ω5(u·v):
   - `LEv_lower` (u,v coprime to 6): (n/2)·ra·rb − 2^W/2 ≤ #{x ∈ [1,n] even, gcd(x,uv)=1}
   - `LT_lower`  (u,v coprime to 6): (n/6)·ra·rb − 2^W/2 ≤ #{x ≡ 3 (6), gcd(x,uv)=1}
   - `LE_lower`  (u,v odd: covers LTT with τ,τ' ∈ T and LTU with τ ∈ T, u ∈ U): (n/3)·ra·rb − (2/3)2^W ≤ #{x ∈ E, gcd(x,uv)=1}
   - `LT1_lower` (for X(k,r)): (n/6)·rk − 2^W/2 ≤ #{x ≡ 3 (6), gcd(x,u)=1}, with W ≥ ω5(u)
   - `LU1_lower` (for Y(k)): (n/3)·rk − (2/3)2^W ≤ #{x unit, gcd(x,u)=1}
   Because the count is an integer, the ceil in crit.c follows immediately (`Int.ceil_le`).
4. Monotonicity:
   - `rho5_mul_ge`: ρ5(u)ρ5(v) ≤ ρ5(uv)
   - `omega5_mul_le`: ω5(uv) ≤ ω5(u)+ω5(v)
   - `rho5_nonneg`, `rho5_le_one`

## W / W2 (SieveW.lean)
- `L i` = i-th prime ≥ 5 (list 5..43). `L_complete` (by decide +kernel) certifies the list for i < K = 12.
- `split_exists` (sorting/exchange lemma): let A, B be disjoint sets of primes ≥ 5 with |A∪B| = m ≤ 12. Then there is I ⊆ range m with
  ∏_{i∈I} L i ≤ ∏A and ∏_{i ∈ range m \ I} L i ≤ ∏B.
- `Split n m` (decidable): the first m primes ≥ 5 split into two parts, each with product ≤ n.
- `omega5_mul_lt_of_not_split`: if m ≤ 12 and ¬Split n m, then ω5(uv) < m for all 1 ≤ u,v ≤ n.
- `omega5_lt_of_prod_gt`: if m ≤ 12 and n < ∏_{i<m} L i, then ω5(u) < m for 1 ≤ u ≤ n.
- Instances: `omega5_le_W_140316` (ω5(u) ≤ 5) and `omega5_mul_le_W2_140316` (ω5(uv) ≤ 8) for u,v ≤ 140316.
  Each decide takes under a second.
- Relation to crit.c: `w2check.py` confirms that crit.c's `W2of(n)` equals max{m : Split n m} on 6002 tested n
  (1..2999 plus 3000 random n up to 2·10^6, and 81578, 82558, 140316). `Wof(n)` is max{m : ∏_{i<m} L i ≤ n} by definition.
  So for any specific n (or for n2 of a box, since everything is monotone in n), the lead obtains ω5(uv) ≤ W2(n) through
  `omega5_mul_lt_of_not_split n (W2+1) _ (by decide +kernel)`. W2 ≤ 10 for n ≤ 2·10^6, so K = 12 suffices.
  The equality W2of = max Split is only checked numerically, not proved. The proved statement uses `Split`, which is what is needed.

## Caveats
- The bounds use ρ5 of the actual elements. The step "ρ of the rank-a element ≤ ρ5(u) for rank(u) ≥ a", the float rounding
  (`- 1e-7` in `pceil`), and the use of nL = n1 ≤ n for the main term are crit.c-level steps. They are not formalized here.
  Note: the lemmas hold for each n separately. If n1 ≤ n, then (n1/2)·ra·rb ≤ (n/2)·ra·rb, so using nL is sound.
- `errcheck.py` brute-forces 3000 random (n, Q) per class. The bound is never exceeded, and the ratio reaches 1.0, so all four
  constants are attained (for example at ω=0).
