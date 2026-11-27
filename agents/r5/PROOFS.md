# R5: written proofs of (1) the tail half of Lemma M and (2) the diagonal strip

All scripts that back a numerical claim are in `agents/r5/` (list at the end).
Conventions: `q = n/6` is a real number; "count units" means plain numbers of integers, "q-units" means divided by q.

---------------------------------------------------------------------------

## 0. SUMMARY OF WHAT IS FALSE OR INCOMPLETE IN THE INHERITED SKETCHES (read first)

Items marked FALSE are statements in `docs/prior_transcript.txt` (Lemma M "Tail" paragraph, strip paragraph) that I checked and that fail as written.

**F1 (FALSE as a sufficient condition).** "The tail is fine if f(delta) <= delta/10."
With the transcript's own constants the condition needed is of the form f(delta) <= delta/36 or stronger (derivation in Remark 2.3a below).
So `delta/10` does NOT imply the tail inequality.
What rescues it: T2b certified the much stronger `B(delta,70) <= 1.4555e-6 (2 delta)^70`, i.e. `f(delta)/delta <= 2.91e-6`.
The proof in Section 1 uses only that, not `delta/10`.

**F2 (FALSE).** "A demand involving a vertex of rho = delta has LB >= 2q * 0.9 * delta - D - 2^omega" (partner has rho >= 0.9).
The partner of a light vertex in the heavy/light interleave is only a vertex above the MEDIAN of its sequence.
For the adversarial sets the median is far below 0.9 (`partner_test.py`, n = 10^6: lowest 10% of units: median 0.727; lowest 20%: 0.778; lowest 30%: 0.796; T_A = lowest 70% of T: 0.891; lowest 50%: 0.837).
Correct bounds: partner rho >= s (the smaller socket) gives LB >= 2q s^2 - e - D (used below); partner a bulk vertex gives LB >= q s - e - D.

**F3 (FALSE constant).** "D < n f(delta)".
The set L = T_A u U mixes two populations, each with count <= n B(delta).
Correct: `D < c(delta) <= 2 n B(delta) = 12 q B(delta)` (Lemma 2.1(d), 2.2).

**F4 (FALSE constant, but the n0 formula is right).** "there are at most 2 n f(delta) such demands".
Correct: each vertex lies in at most 2 demands and L has two populations, so at most `4 n B(delta) = 24 q B(delta)` demands.
The dossier's `3.5e-5 q` in the n0 inequality is `24 * 1.4513e-6 q = 3.4831e-5 q`, i.e. it already uses the correct count 4n f(1/2). Only the prose is wrong.

**F5 (the D = 0 question).** `delta_D` is NOT 0 when D = 0.
`delta_D = min(1/2, min_L rho) > 0`, nothing is discarded, and the kept vertices with rho < 1/2 are ALL vertices of L with rho < 1/2.
They exist only for n >= 37,182,145 (units) / 111,546,435 (T) (Lemma 1.9), and they are handled by Prop 2.4, which needs no discarding.

**Which route is valid.** Both pieces are needed and they do different jobs.
- The dossier's atom "6 eps at rho = 1/2" is valid ONLY for vertices whose true rho is >= 1/2 (set Z1: large-prime part < 0.9).
- It is INVALID for a vertex with true rho < 1/2 (set Z2): giving it the value 1/2 overstates its lower bound.
- Z2 vertices are therefore (a) placed in the model as placeholders of value 1/2 (so the sequence arrangement and the population domination are unaffected), (b) their incident demands are removed from the bulk list, and (c) re-inserted as "tail demands" handled by Prop 1.6, after the adaptive discard.
So the atom must have mass `6 (eps_tail + f(1/2)) q` in each population, not `6 eps_tail q`.
Numerically the bulk margin is insensitive: it is 0.06240351 for every atom 6*eps with eps in {0, 4.64e-6, 6.0836e-6, 6.1e-6, 3e-5, 1e-4, 1e-3} (`bulk.py`, `out_bulk_*.txt`).
It starts to drop only above 1e-3 (0.0303 at eps = 5e-3). So the "0.17% slack" of eps_tail is irrelevant for the margin.

**F6 (strip).** The Shift Lemma as stated is TRUE (proved as Lemma 1.4, tested 200,000 random cases) and "deletions never hurt" is true for deleting DEMANDS.
But (i) deleting a VERTEX of an interleaved path is not deleting a demand (its two neighbours become a new pair, i.e. an insertion), and (ii) in the interleave the correct monotone operation is "remove the LIGHTEST elements" (pairs dominate); removing the heaviest makes pairs smaller (counterexample in Lemma 1.5(c)).
The transcript's final line `0.354 - 0.1 - 0.1 - 0.01 > 0` is the wrong test: the finite-n error terms (4^W, CRT, tail) must also be paid.
The correct statement is `0.354 - 0.1 - 0.1 - 0.01 = 0.144 > 0.0625` (that is what n0 needs), and Section 3 redoes the arithmetic with every term explicit (final slack 0.2465 q at n0).

**F7 (open, outside my scope but found).** The "(10/3) C" shift accounting for the CRT error is not justified by the Shift Lemma when D is large.
Shift needs the inserted pairs to have LB >= s; the extra (lightest) vertices can form pairs of two light vertices with LB = 2q/4 - D_E - e, which is <= 0 once D_E >= q/2.
A valid replacement is to absorb the CRT error into the population (atoms of mass c_U/q, c_T/q at rho = 1/2); this is proved in 3.3 and costs little (bulk margin 0.0613 at q = 59269.5; preliminary scan: margin(q) q clears 4^W + O(1) at q ~ 22,500-23,000, i.e. n ~ 1.4e5; float, cells-model, NOT certified).

**F8 (strip numbers).** Exact continuum strip margin (Fractions) is 257/715 = 0.359441 (no atom for CRT) and 8867/26125 = 0.339407 (atoms for CRT at q0 = 59269.5).
The pipeline's 0.35444 is 0.005 more conservative than the exact continuum value.

---------------------------------------------------------------------------

## 1. TOOLBOX (all elementary, all proved here)

### 1.0 Notation and interface hypotheses

Units: `x <= n, gcd(x,6) = 1`.  T = odd multiples of 3.  E = integers `<= n` that are `2,4 (mod 6)`.  S = multiples of 6.
`rho(x) = prod_{p | x, p >= 5} (1 - 1/p)`.

Instance: `U` = the k units of A; `T_A` = T minus r deleted; `D = k - 1 - r = |D_E| + |D_S| >= 0` deletions from E u S; `L = T_A u U`; `m <= floor(n/6)` is the cycle parameter.

`W(n)` = largest w with `P_w <= n`, where `P_w` = product of the first w primes >= 5 (so W(n) = max number of distinct primes >= 5 dividing an integer <= n).
`e(n) := 4^{W(n)}`.

Certified value of a vertex x (P0 = 31, eta = 1/10):

$$
\mathrm{cert}(x)=\max\Big(\tfrac12,\ \tfrac9{10}\prod_{p|x,\,5\le p\le 31}(1-\tfrac1p)\Big)\quad (x\notin Z_1\cup Z_2),\qquad \mathrm{cert}(x)=\tfrac12\quad (x\in Z_1\cup Z_2).
$$

`Z1` = {x : prod_{p|x, p>31}(1-1/p) < 9/10} (T2b: `|Z1 ∩ units| <= 4.6323e-6 n`, same for T).
`Z2` = {x : rho(x) < 1/2} (T2b: `<= 1.4513e-6 n` per population).
For `x ∉ Z2`: `cert(x) <= rho(x)` (if `x ∈ Z1 \ Z2` because `rho(x) >= 1/2 = cert(x)`; otherwise because the large-prime part is >= 9/10 and rho >= 1/2).
For `x ∈ Z2` cert is NOT a lower bound of rho. This is the whole reason for Part 1.

Constants used: `eps_t = 4.6323e-6`, `eps_2 = 1.4513e-6`, `eps_tot = 6.1e-6 >= eps_t + eps_2`, `beta = 1.46e-6`, `c_U = 533 = ceil(2*799/3)`, `c_T = 799` (CRT constant C = 799), `g = 1/200`, `h = 1/20`.

**Interface hypotheses (inputs I take from other agents; I do not reprove them).**

(H-R) Theorem R (T2b): for all `alpha > 0`, `delta in (0,1)`: `#{x <= n unit : rho(x) <= delta} <= n B(delta,alpha)` and the same for T, where `B(delta,alpha) = delta^alpha Pi(alpha)`.
Certified: `B(1/2, 68.59) <= 1.4513e-6`, `B(1/2, 70) <= 1.455455e-6`.
Since `B(delta,70) = (2 delta)^70 B(1/2,70)`:

$$
B(\delta,70)\ \le\ \beta\,(2\delta)^{70}\qquad(0<\delta\le \tfrac12),\ \ \beta=1.46\times10^{-6}.
$$

(H-CRT) For all y (cumulative, from `crt_all.py`, C = 799):

$$
\#\{x\ \text{unit}\le n:\ \mathrm{cert}(x)\le y\}\le q\,F_U(y),\qquad \#\{\tau\in T:\ \mathrm{cert}(\tau)\le y\}\le q\,F_T(y),
$$

with `F_U(y) = a_U 1[y >= 1/2] + 2 sum_{S: v(S) <= y} d(S)`, `F_T(y) = a_T 1[y >= 1/2] + sum_{S: v(S)<=y} d(S)`, `v(S) = max(1/2, (9/10) rho_31(S))`, `d(S)` the signature density, and atoms

$$
a_U = 6\,\varepsilon_{tot} + c_U/q,\qquad a_T = 6\,\varepsilon_{tot} + c_T/q .
$$

(Reason: signature count error <= (2/3)C = c_U for units and C = c_T for T, plus `|Z1 u Z2| <= (eps_t + eps_2) n = 6(eps_t+eps_2) q`.  For y < 1/2 both sides are 0.)

(H-cyc) Cycle shape (Lemma 2 and the transcript's construction): after fixing the kept sets `U' ⊆ U`, `T_A' ⊆ T_A`, `j <= |U'|`, `t <= |T_A'|`, `t + j = m + 1`.
The bridge vertices form a path `u_2 - w - u_3 - ... - u_1` and the T-block vertices a path `tau_1 - e - ... - tau_t`, in ANY order, except that at most 4 vertices (defect/pad endpoints) are forced to path ends.
Demands: one connector per consecutive pair on the bridge path (type "link", candidates in E u S, mass 3q) and on the T path (type "T", candidates in E only, mass 2q), plus at most 2 pads.
Every L-vertex is a socket of at most 2 demands (a vertex has exactly 2 cycle edges).

(H-def) Special demands (pads) and the O(1) demands created by moving constrained vertices to path ends number at most `s_O = 10` and each has LB >= 0.1 q (P-Defect, T1: min LB 1/7 q for kappa >= 0.05; the kappa < 0.05 case is the hand argument).
I do NOT verify (H-cyc) fine print or (H-def); see Section 4.

### 1.1 Lists, goodness, Lemma G

For a finite multiset `Λ` of reals let `N_Λ(v) = #{λ ∈ Λ : λ <= v}`.
`Λ` is **good** if `N_Λ(v) <= v` for all real `v >= 0`; **Δ-good** (Δ >= 0) if `N_Λ(v) <= max(0, v - Δ)` for all `v >= 0`.

**Lemma 1.1 (equivalent forms).**  Let `λ_(1) <= λ_(2) <= ...` be the sorted list.  Then Λ is good iff `λ_(i) >= i` for all i, and Δ-good iff `λ_(i) >= i + Δ` for all i.

*Proof.* Good, (⇒): take `v = λ_(i)`; then `N(v) >= i`, so `i <= N(v) <= v = λ_(i)`.  (⇐): given v, let N = N(v); if N = 0 there is nothing to show, otherwise `λ_(N) <= v` and `λ_(N) >= N`.
Δ-good is identical with `v - Δ`. ∎

**Lemma 1.2 (Lemma G).**  Let `X_d` be finite sets (candidates of demands d) and `λ_d` numbers with `|X_d| >= λ_d`.  If `{λ_d}` is good then the `X_d` have a system of distinct representatives.

*Proof.* `|X_d| <= v` implies `λ_d <= v`, so `N_{|X|}(v) <= N_λ(v) <= v`; hence the sorted sizes satisfy `s_(i) >= i` (Lemma 1.1).
Process the demands in order of increasing size: the i-th set has at least i elements and at most i - 1 are already used. ∎

**Lemma 1.3 (monotone operations).**
(a) A sublist of a good (Δ-good) list is good (Δ-good).
(b) If there is an injection `φ: Λ' → Λ` with `λ'(d) >= λ(φ(d))` and Λ is Δ-good then Λ' is Δ-good.
(c) If Λ is Δ-good and `σ <= Δ` then `Λ_σ = {max(0, λ - σ)}` is `(Δ - σ)`-good.

*Proof.* (a), (b): `N_{Λ'}(v) <= N_Λ(v)`.  (c): `N_{Λ_σ}(v) = N_Λ(v + σ) <= max(0, v + σ - Δ)`. ∎

**Lemma 1.4 (Shift / insertion / tail, the combination lemma).**
Let Λ be Δ-good; let Ins be a multiset of s numbers each `>= I`; let Θ be a good list with `|Θ| <= τ`.
If `Δ >= s + τ` and (`s = 0` or `I >= s + τ`), then `Λ ⊎ Ins ⊎ Θ` is good.

*Proof.* Fix `v >= 0` and write `N(v) = N_Λ + N_Ins + N_Θ`.
Case `v < Δ`: `N_Λ(v) = 0`.  If `v < I` (or s = 0) then `N_Ins(v) = 0` and `N(v) = N_Θ(v) <= v`.  If `v >= I` then `N(v) <= s + τ <= I <= v`.
Case `v >= Δ`: `N(v) <= (v - Δ) + s + τ <= v`. ∎

*The Shift Lemma of the transcript is the case Θ = ∅:* a list with `x_(i) >= i + s` (that is s-good, Lemma 1.1) into which s values each `>= s` are inserted has `y_(i) >= i`.
It is true (random test `test_shift.py`: 200,000 cases incl. reals and ties, 0 violations; combination lemma `test_combine.py`: 211,139 admissible cases, 0 violations).
Necessity of "each >= s": `x = (2,3,4)`, `s = 1`, insert 0.5 gives `(0.5,2,3,4)`, not good; inserting exactly s = 1 gives `(1,2,3,4)`, good.
Necessity of `Δ >= s + τ` is clear (`x_(i) = i + s - 1` fails).
"Deleting list entries never hurts" is Lemma 1.3(a): true for demands.  It is NOT the same as deleting a vertex from a path (Lemma 1.5(d)).

### 1.2 Interleaved path lists

For a sorted vector `x_1 <= ... <= x_N` (N >= 2) the heavy/light path is `H_1 L_1 H_2 L_2 ...` with `H_i = x_{N+1-i}` and `L_i = x_i`.
Its pair products are

$$
A_i = x_{N+1-i}\,x_i\ \ (1\le i\le\lfloor N/2\rfloor),\qquad B_i = x_i\,x_{N-i}\ \ (1\le i\le\lceil N/2\rceil-1),
$$

(this is `interleave_prod` in the scripts; numerically checked).  Write `P(x)` for the list of these N - 1 numbers.

**Lemma 1.5.**
(a) (P1) If `y_i >= x_i` for all i (same length) then `A_i(y) >= A_i(x)`, `B_i(y) >= B_i(x)`; so `P(y)` dominates `P(x)` through an index-preserving bijection.
(b) (P2, remove the LIGHTEST) Let `x` have length N, `0 <= s < N`, and let `y` have length `N' = N - s` with `y_i >= x_{s+i}` for all i.
Then `A_i(y) >= A_i(x)` for `1 <= i <= floor(N'/2)` and `B_i(y) >= B_i(x)` for `1 <= i <= ceil(N'/2) - 1`; these index sets lie inside the index sets of x.  So P(y) dominates an injected sublist of P(x).
(c) Removing the HEAVIEST is not monotone: `x = (1,1,10,10)` has `P(x) = (10,10,10)`; `x' = (1,1,10)` has `P(x') = (10,1)`.
(d) (run insertion) Inserting `e >= 1` new vertices as one contiguous run between two consecutive vertices of a path (or at an end) removes at most one pair and adds at most `e + 1` pairs.

*Proof.* (a) clear.  (b) `A_i(y) = y_{N'+1-i} y_i >= x_{s+N'+1-i} x_{s+i} = x_{N+1-i} x_{s+i} >= x_{N+1-i} x_i = A_i(x)`; `B_i(y) = y_i y_{N'-i} >= x_{s+i} x_{N-i} >= x_i x_{N-i}`.  The index ranges are contained because `N' <= N`.  (c) direct.  (d) the run `x_1..x_e` between `v, v'` replaces the pair `(v,v')` by `(v,x_1),(x_1,x_2),...,(x_e,v')`. ∎

(Test `test_interleave.py`: 30,000 random cases of P1 and P2, 0 violations.)

### 1.3 Pool counts (what a demand's candidate set contains)

For a squarefree g coprime to 6 with `ω(g)` prime factors, let `ρ(g) = prod_{p|g}(1 - 1/p)`.

**Lemma 1.6.**
(link) The number of evens `e <= n` coprime to g is at least `(n/2) ρ(g) - 2^{ω(g)}`.
(T-type) The number of `e ∈ E` coprime to g is at least `(n/3) ρ(g) - (2/3) 2^{ω(g)}`.

*Proof.* Evens: `e = 2f`, `f <= floor(n/2)`, `gcd(e,g) = gcd(f,g)`.  By Möbius, the count is `Σ_{d|g} μ(d) ⌊n/(2d)⌋ = (n/2) ρ(g) - Σ μ(d){n/(2d)}`.  The terms with `μ(d) = +1` contribute `> -1` each and there are at most `2^{ω(g)}` of them; the others contribute `>= 0`.
E: `d` coprime to 6 maps `{2,4 mod 6}` to itself under `f -> d f`, so `#{e ∈ E: d | e} = |E_{⌊n/d⌋}|` where `|E_N| = N/3 + θ_N`, `θ_N ∈ [-1/3, 2/3]`.  Then the count is `Σ μ(d)(⌊n/d⌋/3 + θ) = (n/3) ρ(g) + Σ μ(d)(θ_d - {n/d}/3)` and each summand has absolute value `<= 2/3`. ∎

(Test `test_counts.py`: 4000 random (n, g), all bounds hold, min slack 1.5 resp. 0.37.)

For a demand `d` with sockets `a, b` (vertices of L) take `g = ` product of the primes `>= 5` dividing `ab`.
Then `ρ(g) >= ρ(a) ρ(b)` (a prime shared by a and b is counted once; `1 - 1/p <= 1`), `ω(g) <= 2W(n)` and `2^{ω(g)} <= e(n)`.
Deleted elements remove at most D candidates.  Hence

$$
|X_d|\ \ge\ 3q\,\rho(a)\rho(b)-e-D\ \ (\text{link}),\qquad |X_d|\ \ge\ 2q\,\rho(a)\rho(b)-e-D\ \ (\text{T-type}). \tag{1.1}
$$

Both are `>= 2q ρ(a)ρ(b) - e - D`.  The same bounds hold with `ρ` replaced by `cert` for sockets outside Z2.

**Lemma 1.7 (Slack).**  `|T_A| + k - (m+1) = |T| + D - m >= D`.
*Proof.* `|T_A| = |T| - r`, `k = r + D + 1`, and `m <= floor(n/6) <= |T|`. ∎
Consequently after discarding any `x <= D` vertices of L there are still `|T| + D - m - x >= 0` spare vertices, so `j = min(k', m+1)`, `t = m + 1 - j` satisfy `j <= k'`, `t <= |T_A'|` (if `j = k'` then `t = m+1-k' <= |T_A'|` by the slack, otherwise `t = 0`).

**Lemma 1.8 (discretisation).**  Let `Q` be nondecreasing with at most J discontinuities in `(0, κ)`, `N = κ q` an integer, `x_i = Q(i/q)`.  For every `w >= 0`

$$
\#\{p\in P(x):p\le w\}\ \le\ 2q\,\big|\{s\in(0,\kappa/2]:Q(s)Q(\kappa-s)\le w\}\big|+J+2 .
$$

*Proof.* Put `φ(s) = Q(s) Q(κ - s)`.  Then `B_i = φ(i/q)` and `A_i = Q(i/q) Q((N+1-i)/q) >= φ(i/q)`.  All indices have `s = i/q <= κ/2`.
φ is piecewise constant with at most J breakpoints on `(0, κ/2]` (each discontinuity c of Q produces exactly one, at `c` or `κ - c`), so `S_w = {φ <= w}` is a union of at most `(J+2)/2` maximal intervals, and an interval of length ℓ contains at most `qℓ + 1` points of `(1/q) Z`.
Count A and B separately and add. ∎

Numerically the excess is tiny (`disc_lemma_test.py`: at most 2.2 against the proved 906 for the two-population strip lists, q = 59,269 and 300,000).

### 1.4 Rankin facts (statement of what is used)

**Lemma 1.9.**
(a) If `ρ(x) < 1/2` and `x` is a unit then `x >= 5·7·11·13·17·19·23 = 37,182,145`; if `x ∈ T` then `x >= 111,546,435`.
(b) `W(n) <= 1 + ln(n/5)/ln 7` and `4^{W(n)} <= 4 (n/5)^{ln 4/ln 7}`, `ln4/ln7 = 0.71241`.
(c) For `n >= 3.5e5` set `δ_0(n) = (1/2)(2 n β)^{-1/70}`.  Then every vertex of L has `ρ > δ_0(n)`.

*Proof.* (a) For `w <= 6` primes `>= 5` we have `ρ >= 4/5·6/7·10/11·12/13·16/17·18/19 = 0.5131 > 1/2`, so `ρ < 1/2` needs at least 7 distinct primes `>= 5`, hence `x >= 5·7·...·23`; for T multiply by 3.
(b) `P_w >= 5·7^{w-1}`.
(c) By (H-R), the number of units (resp. elements of T) `<= n` with `ρ <= δ_0` is at most `n β (2δ_0)^{70} = 1/2 < 1`, hence 0. ∎

---------------------------------------------------------------------------

## 2. PART (1): THE TAIL HALF OF LEMMA M

### 2.1 The adaptive threshold

For `δ ∈ (0, 1/2]` let `c(δ) = #{x ∈ L: ρ(x) < δ}` (left-continuous, nondecreasing).
`δ_D := max{δ ∈ (0,1/2] : c(δ) <= D}`.  Discard `X = {x ∈ L : ρ(x) < δ_D}`.  Let `x = |X| = x_U + x_T`.

**Lemma 2.1.**
(a) The max exists; `0 < δ_D <= 1/2`; `|X| = c(δ_D) <= D`; `X ⊆ Z2`.
(b) If `D = 0` then `δ_D = min(1/2, min_L ρ)`, `X = ∅`.
(c) If `δ_D = 1/2` every vertex of L with `ρ < 1/2` is discarded: there is no kept tail.
(d) If `δ_D < 1/2` then `D < c(δ)` for every `δ ∈ (δ_D, 1/2]`; consequently `D < c(1/2)` and, for every kept vertex with `ρ = s < 1/2` and every `α > 0`: `D <= 2 n B(s, α)`.

*Proof.* (a) `c(δ) = 0` for `δ <= min_L ρ` (finite set, `ρ > 0`), so the set is nonempty (this is why `δ_D > 0` even for D = 0), and left-continuity gives the maximum.
(b) `c(δ) <= 0` iff `δ <= min ρ`.  (c) clear.  (d) by maximality `c(δ) > D` for `δ > δ_D`.  For `δ ∈ (s, 1/2]`: `D < c(δ) <= #units(ρ <= δ) + #T(ρ <= δ) <= 2 n B(δ,α)` by (H-R).  Let `δ ↓ s` (B is continuous in δ). ∎

(The numerical check of 2.1 on 20,000 random lists, including D = 0, is in `test_combine.py`.)

**Lemma 2.2 (counts).**
`c(1/2) <= 2·1.4513e-6 n = 1.7416e-5 q`.  For every `s ∈ (0,1/2]`: `#{x ∈ L: ρ(x) <= s} <= 12 q B(s,70) <= 12 q β (2s)^{70}`.
The number of demands having a socket in `Z2` that is kept and used is at most `2 (c(1/2) - x)`.
The number of demands with a socket of `ρ <= s` is at most `24 q B(s,70)`.
*Proof.* n = 6q; two populations; each used vertex is a socket of at most 2 demands (H-cyc). ∎

Define the **tail family** `𝒟_t` = demands with a socket in Z2 (all of whose sockets are kept).  Then

$$
|\mathcal D_t|\le 2\,(c(1/2)-x)\le 24\,\varepsilon_2\,q = 3.4831\times10^{-5}\,q. \tag{2.1}
$$

For `n < 37,182,145`, `Z2 = ∅`, `δ_D = 1/2`, and the whole of Part 1 is vacuous.

### 2.2 Lower bound for a tail demand

**Lemma 2.3.**  Let `d ∈ 𝒟_t` with `δ_D < 1/2` and `s = min(ρ(a),ρ(b)) ∈ [δ_D, 1/2)`.
Then `|X_d| >= ℓ(s)` with

$$
\ell(s)=2q\,s^{2}-12\,q\,\beta\,(2s)^{70}-e(n).
$$

*Proof.* By (1.1) and `ρ(a)ρ(b) >= s^2`, `|X_d| >= 2q s^2 - e - D`.  By Lemma 2.1(d) with α = 70 and (H-R), `D <= 2 n B(s,70) = 12 q B(s,70) <= 12 q β (2s)^{70}`. ∎

(This replaces the claim "LB >= 1.8 q δ - n f(δ) - n^{o(1)}": the constant 1.8 needed a partner of rho >= 0.9, which is false (F2); I use the partner only through `ρ >= s`.  The loss `s^2` instead of `s/2` is harmless because the count of such demands is doubly-exponentially small.)

**Remark 2.3a (why `f(delta) <= delta/10` is not enough).**
Suppose, as in the transcript, the partner of the light socket is only known to be a bulk vertex (`rho >= 1/2`, the best one can say in general, see F2).
Then a T-type demand has `LB >= q s - e - D` with `D <= 12 q f(s)`, while the number of demands with a socket of rho <= s is up to `24 q f(s)`.
Lemma G at the demand of rho = s needs `24 q f(s) <= q s - 12 q f(s) - e`, i.e. `f(s) <= s/36 - e/(36 q)`.
Even with the transcript's partner value 0.9 (`1.8 q s - 12 q f - e >= 24 q f`) one needs `f(s) <= s/20 - ...`.
So `f <= s/10` does not suffice; the certified `f(s)/s <= 2.91e-6` does, with room 10^4.

### 2.3 The tail list is good

**Proposition 2.4.**  Let `n >= 3.5e5` and assume

$$
(T^*)\qquad 1.9997\; q\,\delta_0(n)^2\ \ge\ e(n),\qquad\text{and}\qquad e(n)\le q/10 .
$$

Then `Θ = {ℓ(s(d)) : d ∈ 𝒟_t}` is a good list.

*Proof.* If `δ_D = 1/2` then `Θ = ∅`.  Assume `δ_D < 1/2`.
`ℓ` is continuous and increasing on `(0,1/2]`: `ℓ'(s) = 4 q s - 1680 q β (2s)^{69} > 0` (min of `ℓ'/(qs)` over `(0,1/2]` is 3.995, `tail_numeric.py`).
Every kept vertex has `ρ > δ_0` (Lemma 1.9(c)), so every `s(d) > δ_0`.
Fix `v >= 0` with `N_Θ(v) >= 1`.

*Case `v >= ℓ(1/2)`.*  `N_Θ(v) <= |𝒟_t| <= 3.4831e-5 q` by (2.1) and `ℓ(1/2) = q/2 - 12 q β - e >= q/2 - 1.8e-5 q - q/10 >= 3.5e-5 q`.  So `N_Θ(v) <= v`.

*Case `v < ℓ(1/2)`.*  Let `s_v ∈ (δ_0, 1/2)` with `ℓ(s_v) = v`.
`ℓ(s(d)) <= v` iff `s(d) <= s_v`, so by Lemma 2.2 `N_Θ(v) <= 24 q B(s_v,70)`.
We need `24 q B(s_v) <= ℓ(s_v)`, i.e. `36 q B(s_v) + e <= 2 q s_v^2`.
Since `B(s) <= β (2s)^{70} = 4β s^2 (2s)^{68} <= 4 β s^2`, we have `36 q B(s_v) <= 144 β q s_v^2 <= 2.1024e-4 q s_v^2`, so it suffices that `e <= 1.99979 q s_v^2`, which follows from `(T^*)` because `s_v > δ_0`. ∎

**Lemma 2.5 (T* holds for all n >= n0 for which a kept tail exists).**  For `n >= 37,182,145`:
by Lemma 1.9(b), `e(n) <= 4 (n/5)^{0.71241} = 1.271 n^{0.71241}`.
And `1.9997 q δ_0^2 = (1.9997/24) (2β)^{-1/35} n^{34/35} = 0.1199 n^{0.97143}`.
The ratio is `0.0943 n^{0.25902}`, increasing, and `= 8.6` at `n = 37,182,145`.
Also `e/q <= 1.7e-2` for n >= n0 (table in 3.4).
Numerics: at the primorials `P_w` the margin `1.9997 q δ_0^2 / 4^w` is 165 (w = 7), 1089 (w = 8), 7652 (w = 9), ... (`tail_numeric.py`); at `n = 10^8, 10^20, 10^50, 10^100, 10^1000` the log-inequality holds with room 2-600 (`tail_numeric.py`); `tail_grid.py` checks `ℓ(s) >= 24 q B(s)` on a 200,000-point grid of `s ∈ (δ_0, 1/2)` for six values of n (min of the difference is positive, e.g. 2.7e6 at n = 3.7e7).

### 2.4 Combination with the bulk, and exactly how eps_tail and f(1/2) enter n0

**Hypothesis (H-bulk).**  After the discard of X, remove from the demand family the demands with a socket in `Z2`.  The remaining demands have lower bounds `λ(d) = 3q cert(a) cert(b) - e - D` (link) / `2q cert(a) cert(b) - e - D` (T-type) in the sense of (1.1) (valid, because both sockets are outside Z2).
The bulk certificate says: this list is `Δ_b`-good, with

$$
\Delta_b=\ m_b\,q-\tfrac{10}{3}C-e-9\qquad(\text{dossier form},\ m_b = 0.0624),
$$

(equivalently, in the atom form of 3.2, `Δ_b = m_b(q) q - e - O(1)`).

**Proposition 2.6.**  Assume (H-bulk) in the form above and `(T^*)`.  Discard X as in 2.1 and let the instance after the discard have `D' = k' - 1 - r'` with the true number of E/S deletions `D = D' + x`.  If

$$
\Delta_b\ \ge\ 24\,\varepsilon_2\,q \qquad\Big(\text{i.e. } (m_b-3.4831\times10^{-5})\,q > \tfrac{10}{3}C+4^{W}+9\Big),
$$

then the family of all demands (bulk and tail) satisfies Lemma G.

*Proof.* The discard turns the instance into one of the same type with `(k', r')` and `x` extra E/S deletions, so every certified lower bound is lowered by at most x; by Lemma 1.3(c) the bulk list is `(Δ_b - x)`-good.
The tail list is good (Prop 2.4) with `|Θ| <= 2(c(1/2) - x)`.
Lemma 1.4 with `s = 0`, `τ = 2(c(1/2) - x)` needs `Δ_b - x >= 2(c(1/2) - x)`, i.e. `Δ_b >= 2 c(1/2) - x`, which is implied by `Δ_b >= 2c(1/2)`, and `2c(1/2) <= 24 ε_2 q`. ∎

So the budget `3.5e-5 q` in the n0 inequality is correct and covers BOTH the re-inserted tail demands and the cost of the discards: if x vertices are discarded the tail list loses 2x demands and the bulk loses x of margin, net `-x`.

Numerics for the n0 inequality (`n0_check.py`, Fractions):
- with `m_b = 0.0624`, budget `3.5e-5 q`, constant 9: `n0 = 355,617` (reproduces T5); with the sharper `3.4831e-5 q`: 355,616.
- sensitivity to the unexplained "+9": each +1 adds ~96 to n0 (const 20: 356,675; const 50: 359,561).
- if one (wrongly) charged a further `x` for a box-corner shift after the discard, the budget would be at most `3c`, `n0 = 355,715`; `4c`: 355,814.

**How the two certified constants enter.**
- `eps_t = 4.6323e-6` defines Z1.  It enters only through the atom `6 eps q` at rho = 1/2 of each population.  The bulk margin is flat (0.06240351) for every atom up to 1e-3, so it does not appear in n0 and its 0.17% slack is irrelevant.
- `f(1/2) <= 1.4513e-6`: (i) enters the atom (`eps_tot = eps_t + eps_2`, again flat); (ii) enters n0 once, through `24 eps_2 q = 3.4831e-5 q` (tail demands, 2.1).  It does not enter the margin.
- Units: the Rankin bound is relative to n, `n = 6q`; per population the tail has `<= 6 eps q` vertices, i.e. `6 eps` in q-units.

### 2.5 Answers to the specific questions

1. What does "kept vertices with rho < 1/2" mean for D = 0? All vertices of L with `ρ < 1/2` (none is discarded); `δ_D = min(1/2, min_L ρ) > 0`.  They exist only for `n >= 37,182,145`.  The tail estimate needs no discarding: it uses `D = 0 <= 12 q B(s)`.
2. Atom at 1/2 vs adaptive drop: both, for different sets (Z1 vs Z2), see Section 0.
3. The claim "LB >= 1.8 q δ - n f(δ) - n^{o(1)}": false constants, replaced by Lemma 2.3.
4. Number of demands: `<= 4 n B(δ)`, not `2 n f(δ)` (2.2).
5. Everything proved above for ALL n >= n0 including astronomically large n, via the explicit `δ_0(n)` (no appeal to `n^{o(1)}`, no Erdős–Weingartner asymptotics, and no condition `f(δ) <= δ/10`).

---------------------------------------------------------------------------

## 3. PART (2): THE DIAGONAL STRIP

### 3.1 Which instances (the continuous range between grid points)

The bulk grid is `h = 1/20` in `(κ, ρ_T, μ)` (`κ = k/q`, `ρ_T = r/q`, `μ = m/q`).
A box `[a, a+h] × [b, b+h] × [c, c+h]` has no feasible `j` iff `κ_lo < μ_hi - 1 + ρ_hi`.  Working out the code (`jlo = max(0, μ_hi - (1-ρ_hi))`, `jhi = min(κ_lo, μ_hi)`), the infeasible boxes are exactly the 20 boxes with `b = a`, `c = 0.95`, `a = 0, 0.05, ..., 0.95`.  They contain exactly the points

$$
a\le\rho_T\le\kappa\le a+h,\qquad 0.95\le\mu\le1 ,
$$

so there `D/q = κ - ρ_T <= h`.
The strip theorem below is proved for the larger set

$$
\mathcal S=\{(k,r,m):\ 1\le k\le q,\ 0\le D=k-1-r\le q/20,\ 1\le m\le\lfloor q\rfloor\},
$$

which contains all 20 strip boxes at every point between grid points (and covers every m, not only mu >= 0.95).

### 3.2 The strip model

For `κ_U, κ_T ∈ g Z ∩ [0,1]` with `κ_T ∈ {κ_U, κ_U + g}` let `Q_U` (resp. `Q_T`) be the quantile function (inverse of `F_U`, `F_T` of (H-CRT), left-continuous version) and define the model list `Λ(κ_U, κ_T)` in q-units:

- U part: the pairs of the heavy/light path of the model vector `Q_U(i/q)`, `i <= κ_U q`, with `LB = 3 M M'` (D = 0, T-links not used);
- T part: the pairs of the path of the vector `Q_T(i/q)`, `i <= (1-κ_T) q`, with `LB = 2 M M'`.

Its continuum margin

$$
M(\kappa_U,\kappa_T)=\inf_{v}\big(v-\mathrm{Mass}(v)\big),\qquad \mathrm{Mass}(v)=\sum_{\text{pieces with LB}\le v} 2\,(\text{length of the piece}),
$$

is computed EXACTLY (Fractions, pieces of constant LB) in `strip_exact.py` (no atom for CRT) and `strip_atom.py` (atoms `a_U, a_T` of (H-CRT) at `q0 = 59,269.5`, i.e. n0 = 355,617):

| model | min over the grid `κ_U = i/200`, `κ_T ∈ {κ_U, κ_U+1/200}` |
|---|---|
| no CRT atom | `257/715 = 0.359441` (at i = 46, κ_T = κ_U) |
| atoms at q0 | `8867/26125 = 0.339407` (at i = 48, κ_T = κ_U) |

(Pipeline value for comparison: 0.35444 = 10137/28600, `κ_T = κ_U` only; its allowance −2/M is 0.005 more than the exact continuum value.)
The atoms decrease with q, and lowering an atom raises every quantile, hence every pair value and the margin.  So `M_s := 8867/26125` is valid for ALL `q >= q0`.

Vertex level versus continuum (`disc_check.py`): the margin of the actual vertex list at q = 59,269 / 200,000 / 10^6 agrees with the continuum value to 1e-4.  The proved bound is Lemma 1.8: `Δ_disc = J_U + J_T + 4 <= 906` (451 + 451 jumps; 452 distinct cert values).

### 3.3 Why the CRT error goes into atoms and not into "shifts"

Real `U'` sorted `u_(1) <= ...` satisfies, by (H-CRT), `#{u ∈ U' : cert(u) <= y} <= q F_U(y)`.  With the atom included in `F_U`, the sorted vector satisfies `u_(i) >= Q_U(i/q)` for ALL i, with no loss of rank.  Same for T.
So the domination is pointwise and Lemma 1.5(a),(b) applies.  (If instead the c lightest real vertices are treated as "extras", the Shift Lemma needs their pairs to have LB >= s, which fails for large D; Section 0, F7.)

### 3.4 The strip theorem

**Theorem 3.1.**  Let `n >= n0 = 355,617`, `q = n/6`, and let `(k, r, m) ∈ 𝒮`.  Assume (H-R), (H-CRT), (H-cyc), (H-def) and `(T^*)`.  Discard X (Section 2.1) and let `k' = k - x_U`, `a' = |T_A| - x_T`.
Take `j = min(k', m+1)`, `t = m + 1 - j` (feasible by Lemma 1.7), bridges `J` = the j heaviest (by cert) vertices of `U'`, T-block `B` = the t heaviest of `T_A'`.
Then the demand family built from `J` and `B` (with the arrangement given in the proof) satisfies Lemma G (sorted lower bounds `>= i`).

*Proof.*

**Step 1 (grid parameters).**

$$
\kappa_U=g\Big\lfloor \tfrac{k'}{g q}\Big\rfloor,\qquad
\kappa_T=\max\Big(\kappa_U,\ g\Big\lceil\tfrac{r+x_T}{g q}\Big\rceil\Big),\qquad
N_U=\lfloor\kappa_U q\rfloor,\ \ N_T=\max(0,\lfloor(1-\kappa_T)q\rfloor).
$$

Then `N_U <= k'` and `N_T <= q - r - x_T <= a'` (note `r + x_T <= k - 1 <= q - 1` because `x <= D`, so also `κ_T <= 1`).
The pair `(κ_U, κ_T)` has `κ_T - κ_U ∈ {0, g}`: indeed `κ_U q > k' - gq` and either `κ_T = κ_U` or `κ_T q < r + x_T + gq`, so

$$
(\kappa_T-\kappa_U)\,q\ <\ (r+x_T-k')+2gq\ =\ x-D-1+2gq\ <\ 2gq ,
$$

using `k' = r + 1 + D - x_U`; both numbers are multiples of g and `κ_T >= κ_U`.
So the model list of 3.2 is available, with margin `>= M_s`.

**Step 2 (base and extras).**
- Bridges.  If `j >= N_U` let the base be the `N_U` heaviest vertices of `J`; if `j < N_U` let the base be all of `J`.  Because `u'_(i) >= Q_U(i/q)` and `J` = top j of `U'`:
for `j >= N_U` the i-th smallest base vertex has rank `k' - N_U + i >= i`, so `>= Q_U(i/q)` and Lemma 1.5(a) gives that the base pairs dominate the model U-pairs index by index;
for `j < N_U` the i-th smallest vertex of J is `u'_(k'-j+i) >= Q_U((k'-j+i)/q) >= Q_U((N_U - j + i)/q)` (as `k' >= N_U`), which is the hypothesis of Lemma 1.5(b) with `s = N_U - j`.
- T-block.  Same with `B`, `a'`, `N_T` (`a' >= N_T`).
- Extras: `e_U = (j - N_U)^+` and `e_T = (t - N_T)^+`.  The extras are the lighter vertices of J (resp. B) not in the base; put them as one contiguous run at one end of the corresponding path (Lemma 1.5(d)); at most 4 constrained vertices are moved to ends (H-cyc), at most 10 special/modified demands in all (H-def).

**Step 3 (number of extras).**  From `κ_U q > k' - gq` we get `N_U > k' - gq - 1`, so `e_U < gq + 1`.
If `j = k'`: `t = m + 1 - k' <= q + 1 - k'`, and `N_T > (1-κ_T) q - 1`, so `e_T < κ_T q - k' + 2`.  Either `κ_T = κ_U` (then `e_T < 2`) or `κ_T q < r + x_T + gq`, whence `κ_T q - k' < gq + x - D - 1 <= gq - 1` and `e_T < gq + 1`.  If `j = m+1 < k'` then `t = 0`.
So `e_U + e_T < 2 g q + 2`, and the number of inserted pairs is `s_ins <= e_U + e_T + 2 < 2gq + 4 = 0.01 q + 4`.

**Step 4 (the lists).**
- Core: the base pairs (after Step 2) dominate an injected sublist of the model list `Λ(κ_U, κ_T)` (Lemma 1.5) in cert values; remove from it every pair having a Z2 socket (it is a tail demand).  By (1.1) the real lower bound of a pair is at least `model - e - D`.
By Lemma 1.8 the vertex model list is `(M_s q - Δ_disc)`-good (for `v` below the smallest LB the count is 0, otherwise `N(v) <= q Mass + Δ_disc <= v - M_s q + Δ_disc`).
By Lemma 1.3(a),(b),(c) the core is `Δ_0'`-good with

$$
\Delta_0'=M_s q-\Delta_{disc}-e-D .
$$

- Inserted: the pairs formed by the extras, the junction pairs, the end placements and the pads; each is `>= I := min(q/2 - D - e,\ 0.1 q)` (two sockets outside Z2 give `2q·(1/4) - D - e`; pads by (H-def)).  Their number is `s_ins + s_O`.
- Tail: Θ of Prop 2.4, `|Θ| <= 24 eps_2 q`.

**Step 5 (apply Lemma 1.4).**  With `s = s_ins + s_O`, `τ = 24 ε_2 q`, it suffices that

$$
\Delta_0'\ \ge\ s+\tau,\qquad I\ \ge\ s+\tau. \tag{3.1}
$$

Numbers, as fractions of q, for ALL `n >= n0` (`q >= q0 = 59,269.5`):

| term | value (fraction of q) | why |
|---|---|---|
| `M_s` | 0.339407 | exact (3.2); monotone in q |
| `D` | 0.05 | `(k,r,m) ∈ 𝒮` |
| `Δ_disc` | 906/q0 = 0.015286 | Lemma 1.8; decreases with q |
| `e` | 1024/q0 = 0.017278 | for `n in [n0, P_6)`, `W = 5`; for `n >= P_6 = 1,616,615`, `e/q <= 6·4^6/P_6 = 0.0152` and `4^w/P_w` decreases since `p_{w+1} >= 19 > 4` |
| `Δ_0'` | 0.339407 - 0.05 - 0.015286 - 0.017278 = **0.256843** | |
| `s` | `(0.01 q + 4 + 10)/q <= 0.01 + 14/q0 = 0.010236` | Step 3, (H-def) |
| `τ` | 3.4831e-5 | (2.1) |
| `s + τ` | **0.010271** | |
| `I` | `min(0.5 - 0.05 - 0.017278, 0.1) = 0.1` | |

(3.1) holds: `0.256843 >= 0.010271` (slack 0.2465 q) and `0.1 >= 0.010271`. ∎

### 3.5 What this changes in the dossier's one-line argument

Dossier: `0.354 - 0.1 - 0.1 - 0.01 > 0`.  The deduction `0.1` for deletions is really `D/q <= h = 0.05` (strip boxes have `κ - ρ_T <= h`), the shift is `2 g q = 0.01 q` (not `2 h q = 0.1 q`: the pointwise strip grid is `g = h/10 = 0.005`, and the extra vertices come from the grid mismatch `κ - κ_U <= g`, `κ_T - κ <= g`).
The comparison that must hold is not `> 0` but `> (finite-n error terms)`; in the version above those terms (4^W, discretisation, CRT-in-atom, tail, O(1)) are explicit and the final inequality is `0.2568 >= 0.0103` with room 0.2465 q.
Even the dossier's own rounder numbers `0.354 - 0.1 - 0.1 - 0.01 = 0.144` exceed the n0-scale requirement `3696/q0 + 3.5e-5 = 0.0624 + 0.00004`.

### 3.6 Numerical test on real integers

`strip_sim.py 355617`: all units and all elements of T up to n, true cert values; adversary U = k lowest-cert units, T_A = T minus r heaviest; D, m random or targeted; construction `j = min(k,m+1)`, heaviest `j`, heaviest `t`, plain interleave and "base + run" interleave; lower bound `3 q cert cert - e - D` / `2 q cert cert - e - D`.
Worst real margin over 300 random strip-type instances: 0.3343 q (D = 0.044 q); over the targeted scan `κ ∈ [0.15, 0.35]`, `D ∈ {0, 0.05 q}`, `m = q`: 0.3309 q.  Prediction of Section 3.4 (without Z-terms, which do not occur at this n): `0.3394 - 0.05 - 0.0173 = 0.272`: consistent (the real data are better than the worst-case model, as expected).

---------------------------------------------------------------------------

## 4. WHAT IS STILL NOT PROVED (honest list)

1. (H-cyc)/(H-def): the placement of the defect endpoints and the pads is only an interface here.  If `u*` (the lightest vertex of U) or `τ_def` is a Z2 vertex that is discarded, P-Defect (which assumes `cert(u*) >= 1/2`) must be re-run on kept vertices.  The strip uses only that there are at most 10 special demands of LB `>= 0.1 q`.
2. The CRT-shift accounting `(10/3) C` for ORDINARY boxes (F7): either supply a transfer lemma for large `D_E`, or replace it by atoms (`bulk_atom.py`: margins 0.0613 at q >= 40,000, 0.0478 at q = 23,000-25,000, 0.0381 at q = 21,000-22,000, 0.0307 at q = 20,000, 0.0253 at q = 15,000; with `4^W = 1024` the inequality `m(q) q > 1033 + 3.5e-5 q` first holds between q = 22,000 and 23,000).  Float, cells model, allowance −0.01 inherited, NOT certified.
3. The "+9" in n0 is undocumented (each +1 costs ~96 in n0).
4. Box-model subtleties (windows `[1-ρ_T-t, 1-ρ_T]`, bridges = heaviest j of the k lowest) are consistent with the strategy "heaviest j of U', heaviest t of T_A'" used here (the worst adversary for T_A deletes the HEAVIEST r; the docstring saying "lightest" is the T1/H1 docstring bug).
5. Theorem R constants are T2b's (iv-arithmetic, X = 2e6); my own run with X = 3e5 (`rankin_check.py`) gives 1.45572e-6 for `B(1/2,70)`, consistent (slightly larger because of the larger tail bound); all my uses have room (I use `beta = 1.46e-6`).

---------------------------------------------------------------------------

## 5. FILES (all in `agents/r5/`)

| file | what |
|---|---|
| `test_shift.py` | Shift Lemma, necessity, deletion, counting form (200,000 cases) |
| `test_combine.py` | combination Lemma 1.4 (211,139 admissible cases) and `δ_D` incl. D = 0 |
| `test_interleave.py` | P1/P2 injections (30,000 cases) |
| `test_counts.py` | pool counts Lemma 1.6, `ρ(ab) >= ρ(a)ρ(b)` |
| `partner_test.py` | refutes "partner rho >= 0.9" (real data, n = 10^6) |
| `tail_numeric.py`, `tail_grid.py` | (T*) for all n, constants of Prop 2.4 |
| `rankin_check.py` | Rankin B(1/2,70), B(1/2,68.59) with X = 3e5 |
| `bulk.py`, `out_bulk_*.txt` | bulk margin vs atom (flat to 1e-3) |
| `bulk_atom.py` | bulk margin with CRT atoms at several q (F7, item 2) |
| `n0_check.py` | n0 as a function of tail budget and the "+9" |
| `strip_exact.py`, `strip_atom.py` | exact Fraction continuum strip margins 257/715, 8867/26125 |
| `disc_check.py`, `disc_lemma_test.py` | vertex-level vs continuum margin; Lemma 1.8 test |
| `strip_sim.py` | strip construction on real integers at n = 355,617 |
