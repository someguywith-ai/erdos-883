# S1: the regime 0 < kappa = k/q < 0.05 (Erdos #883), n >= n0 = 140,317

Files (all in `agents/s1/`): `smallk_cert.py` (exact Fraction certificate), `bisect_n.py`, `scan_n.py`, `kmax_run.py` (threshold in n, extension in kappa), `sim_small.py` (actual-cycle builder + independent verifier), `out_*.txt` (outputs).
Notation as in R5/R6: q = n/6, U = units (gcd(x,6)=1), T = odd multiples of 3, E = {x<=n : x = 2,4 mod 6}, S = multiples of 6, A0 = E u T u S, f(n) = |A0|; rho(x) = prod_{p|x, p>=5}(1-1/p); cert(x) as in R5 s1.0; W(n), e(n) = 4^{W(n)}; P_w = 5*7*11*... (first w primes >= 5), P_7 = 37,182,145.

## 0. Verdict

* The hand sketch in the dossier ("r,D <= 0.05q; if rho* >= 0.2 a light tau exists, else Theorem R gives k <= n f(0.2) <= 0.6 q rho*") is NOT the argument one needs. It only addresses existence of the defect edge and its pad. It never addresses Hall for the other ~q demands (the T-block), the choice of j, or the links. It is also mis-scaled: Theorem R gives k <= n B(0.2,70) ~ 1.4e-33 q, not 0.6 q rho*; the branch rho* < 0.2 is vacuous for n < 37,182,145 (every vertex has rho >= 0.5130, R5 Lemma 1.9a).
* I give a complete replacement. For n0 <= n < P_7 = 37,182,145 it is a closed argument whose only non-elementary inputs are the SAME inherited lemmas the bulk uses (Lemma G, R5 Lemma 1.4/1.5/1.8, pool counts R6 s3.1, (H-CRT) with C=799). The numerical part is ONE exact-Fraction continuum margin of a T-only interleave list, 0.4727 at n0 (needed: 0.1209). There is NO real hole in the regime; the margin is large because with k < q/20 the cycle needs at most r+1 <= k bridges and every bridge-link has LB >= 0.69q.
* Bonus: the same proof works for kappa < 0.3 at n0 (`out_kmax.txt`: needed 0.371 <= 0.4727), so it is an independent check of the dossier's grid boxes with kappa_lo in [0.05, 0.3).
* For n >= P_7 (Z2 vertices, rho < 1/2 exist) the proof additionally imports R5 Prop 2.4/2.6 (tail list, unaudited) and I add the one thing R5 s4.1 left open for this regime: existence of u*, tau_def when u* is a Z2 vertex (Section 7). Conditional on R5's tail machinery.
* Certified range of Theorem S below: all n >= 24,218 (with c_T = 799, J <= 513, g = 1/200). At n0 the slack is a factor 3.9.

## 1. Statement (what must be proved)

**Theorem S.** Let n >= 24,218, q = n/6, A subset of [n], |A| = f(n)+1, with k := |A n U| satisfying 1 <= k < q/20 (note: |A| = f+1 forces k >= 1). Then for every 1 <= m <= floor(n/6), G(A) contains C_{2m+1}.

(|A| > f+1 reduces to |A| = f+1 by passing to a subset that keeps at least one unit; the subset's kappa decides which regime applies. This is the dossier's WLOG, not re-examined.)

Decomposition (R2): r = #deleted T, D_E, D_S = #deleted from E, S, D = D_E + D_S; |A| = f+1 gives r + D = k - 1. So r, D <= k-1 < 0.05q - 1. T_A = T minus deleted, a := |T_A| = |T| - r, |T| = floor((n+3)/6) >= q - 1/3.

Parts of the theorem (the "exact statement" requested): (i) a defect edge u*-tau_def with tau_def in T_A, gcd = 1; (ii) its pad/links survive; (iii) Lemma G holds for the FULL demand list of the cycle (not only the bulk). All three are covered by the single Lemma-G statement of Section 4; k = 1 and small k need no separate treatment (they are the case r = 0, j = 1). Theorem 1 (k = 1) remains an independent proof for every n, and Theorem B (k <= U2(n)/4 ~ n/(24 ln n)) is not needed.

## 2. Inherited inputs (flagged; all used exactly as stated by their authors)

* (L-G) Lemma G (R5 1.2): demands with candidate sets X_d, numbers lambda_d <= |X_d|; if the sorted list satisfies lambda_(i) >= i then an SDR exists. Proved (elementary).
* (L-comb) R5 Lemma 1.4: Lambda Delta-good (N(v) <= max(0, v - Delta)), s inserted numbers each >= I, Theta good with |Theta| <= tau; if Delta >= s + tau and I >= s + tau the union is good. Proved, 211k random cases.
* (L-int) R5 Lemma 1.5 (P1: pointwise domination of vectors gives index-preserving domination of pair lists; P2: removing the LIGHTEST s; run insertion adds <= e+1 pairs). Proved.
* (L-disc) R5 Lemma 1.8: for a vector x_i = Q(lambda + i/q), i <= N, with J jump points: #{pairs <= w} <= 2q |{s in (0, N/(2q)] : Q(lambda+s)Q(lambda+N/q-s) <= w}| + J + 2.
* (L-pool) R6 s3.1 / R5 Lemma 1.6: for squarefree g coprime to 6, omega(g) = w: #{evens <= n coprime to g} >= (n/2)rho(g) - 2^w, #{e in E coprime to g} >= (n/3)rho(g) - (2/3)2^w, #{tau in T coprime to g} >= q rho(g) - 2^w/2; rho(ab) >= rho(a)rho(b); w <= 2W(n). Hence for sockets a, b in L: E-type demand |X| >= 2q rho(a)rho(b) - D_E - e(n); link demand (candidates E u S) |X| >= 3q rho(a)rho(b) - D_E - D_S - e(n).
* (H-CRT) R6 s2 (C = 799, atoms a_T = 6 eps_tot + 799/q at value 1/2, eps_tot = 6.1e-6): #{tau in T : cert(tau) <= y} <= q F_T(y), consequently (Lemma C) the s-th smallest cert value z_(s) of T satisfies z_(s) >= Q_T(s/q), Q_T = left inverse of F_T. For n < P_7: Z2 = empty, and cert(x) <= rho(x) for every x (rho >= 0.51307 > 1/2, product (4/5)(6/7)(10/11)(12/13)(16/17)(18/19)). For n >= P_7 see Section 7.
* Lemma 2 length identity / simple cycle shape: R2 A1 (re-derived in Section 3).

## 3. Strategy and cycle (new; replaces the "j = min(k, m+1), all of U" choice of the bulk)

Given (k, r, D_E, D_S, m): put
  j := max(1, m + 1 - a),  t := m + 1 - j.
Facts: (a) j <= r + 1 <= k (because m <= floor(n/6) <= |T| gives m + 1 - a <= r + 1); (b) 1 <= t <= a (if j = 1 then t = m <= a; if j >= 2 then t = a >= q - 1/3 - 0.05q > 0).
* Bridges: any j distinct units w_1, ..., w_j = u* of A (j <= k). No condition on rho.
* Defect: tau_def in T_A with gcd(tau_def, u*) = 1. Existence (n < P_7): #{tau in T : gcd(tau,u*) = 1} >= q rho(u*) - 2^{omega(u*)} >= 0.5130 (q - 1/3) - 64 and at most r < 0.05q are deleted, so >= 0.46 q - 65 > 0.
* Block: tau_def, and v_1, ..., v_{t-1} := the t-1 elements of T_A \ {tau_def} with largest cert, arranged as the heavy/light interleave (R5 s1.2) in one path.
* Cycle (R2 A1, TU shape):
  u* - tau_def - e_1 - v_1 - e_2 - v_2 - ... - v_{t-1} - e_t - w_1 - l_1 - w_2 - ... - w_{j-1} - l_{j-1} - u* (= w_j).
  Vertices: j + t + t + (j - 1) = 2(m+1) - 1 = 2m+1. For j = 1 the bridge part is just w_1 = u*, and the pad e_t is adjacent to u*. Simple: L-vertices (U, T), e-vertices and links (E u S) are in disjoint classes; e's and links are chosen in ONE SDR, hence distinct. T-links are not used.
* Demands (m in total: t block pairs incl. the pad (v_{t-1}, w_1), and j-1 links):
  - E-type demands: consecutive pairs of the sequence tau_def, v_1, ..., v_{t-1}, w_1; candidates E_A coprime to both.
  - link demands: consecutive pairs (w_i, w_{i+1}); candidates (E u S)_A coprime to both. j - 1 <= r of them.
  Edge conditions: gcd(u*, tau_def) = 1 by choice; every other cycle edge is e/l vs. a socket, guaranteed by the SDR.

## 4. Lemma G for the full list (n0 <= n < P_7; every vertex has cert <= rho and cert >= 1/2)

**4.1 Inserted demands.** Every demand has two sockets with rho >= 1/2, so
  E-type: |X| >= q/2 - D_E - e =: I_E;  link: |X| >= 3q/4 - D - e >= I_E.  Put I := q/2 - D_E - e.

**4.2 Domination chain for the block (Lemma X, done carefully).** Let B = {v_1..v_{t-1}}, N' = t-1, top := (a-1)/q (so top*q is an integer; top <= (|T|-1)/q < 1; top > 1 - kappa_max - 1/(3q) with kappa_max = 1/20).
The i-th smallest cert in B is the (t-i)-th largest of T_A \ {tau_def}; removing the r deleted vertices and tau_def lowers ranks by at most r+1, so it is >= the (t-i+r+1)-th largest of T = z_(a-t+i) >= Q_T((a-t+i)/q) = Q_T(top - (N'-i)/q), by (H-CRT).
Grid: g = 1/200; top' := g floor(top/g), l := N'/q, l' := g floor(l/g) (so l' <= top'), N'' := floor(l' q) <= N', extras N' - N'' < g q + 1. Base := the N'' elements of B with largest cert. Its i-th smallest is >= Q_T(top - (N''-i)/q) >= Q_T(top' - (N''-i)/q) (Q monotone, top >= top'). Hence by P1 its interleave pair list dominates the pair list of the model vector x''_i = Q_T(top' - (N''-i)/q), and, because lambda'' := top' - N''/q >= lambda' := top' - l', and Q is nondecreasing, the model function phi''(s) = Q(lambda''+s)Q(top'-s) dominates phi'(s) = Q(lambda'+s)Q(top'-s) on the (smaller) domain; so by (L-disc) the number of base pairs with model LB <= w is at most q*Mass'(w) + J + 2, where Mass'(w) is the continuum mass of the model (top', l') (weight 2 ds on {s in (0, l'/2] : 2 phi'(s) <= w}). If no piece has 2phi' <= w the count is 0 (all real pair products are >= min phi' > w/2).
Real LB of a base pair = model value minus (D_E + e): N_base(v) <= q Mass'((v + D_E + e)/q) + J + 2.

**4.3 Certified margin.** M(top', l') := inf_w (w - Mass'(w)) (exact Fractions, pieces of constant 2phi', atoms a_T at q0 = n0/6). Computed in `smallk_cert.py` over top' in {1, 0.995, ..., 1 - kappa_max - 2g} and l' in {g, 2g, ..., top'}, kappa_max = 1/20 (13 x ~200 exact margins):
  **M_T(n0 = 140,317) = min M = 26/55 = 0.47272727** (at top' = 1, l' = 1; `out_cert_140317.txt`); same with kappa_max = 1/10: 26/55 (`out_cert_140317_kmax10.txt`).
  At n = 24,218: 792546673313609222933/3158608654964530625000 = 0.250916 (`out_cert_24218.txt`).
Then N_base(v) <= max(0, v - Delta_0), Delta_0 := M q - (J+2) - e - D_E, J <= 513 (number of distinct values of the cumulative C; = 453 at n0).

**4.4 Count of everything not in the base.** The T-sequence has t pairs; base interior pairs number N'' - 1 (if N'' >= 1), so non-base T-pairs <= (N' - N'') + 2 <= g q + 3 (extras run, its two junctions, tau_def end, pad); plus j - 1 <= r links. All have LB >= I (4.1). So s <= g q + 3 + r.

**4.5 Conclusion.** By (L-comb) (tau = 0) the full list is good, hence an SDR exists (L-G), provided
  (a) Delta_0 >= s :  M q >= J + 2 + e + D_E + g q + 3 + r. Since D_E + r <= k - 1 < q/20 it suffices that
  **(M - 1/200 - 1/20) q >= 518 + 4^{W(n)}**   [(S1), with J = 513 and +5]
  (b) I >= s: (1/2 - 1/20 - 1/200) q >= e + 3, trivially true.
At n0: LHS = (0.47273 - 0.055)*23386.17 = 9769 >= 518 + 1024 = 1542 (need M >= 0.12094). (b): 0.395 q = 9250 >= 1027.

**4.6 All n >= n0 (and >= 24,218).** M(top', l'; q) is nondecreasing in q: q enters only through the atom 799/q, a smaller atom lowers F_T pointwise, raises Q_T, raises every pair product, and window shape (top', l') does not depend on q. (S1)'s RHS/q = (518 + 4^W)6/n is decreasing in n on each range of constant W; at the jumps n = P_w: 6(518+4^w)/P_w = 0.1087 (w=5), 0.0171 (6), 0.0027 (7), decreasing since 4/p_{w+1} < 1. So (S1) at n0 implies it for all n >= n0. `bisect_n.py`: (S1) FAILS at n = 24,062 (M = 0.2478 < 0.2480) and HOLDS at 24,218 (M = 0.2509 >= 0.2468) and 25,000, 30,000, ..., 140,317 (scan in `scan_n.py`; same monotonicity argument gives all n >= 24,218; the least n is in (24,062, 24,218]; only multiples of the bisection granularity were tested, so quote 24,218).

## 5. What this gives below n0 and for other kappa

* Theorem S (k < q/20) is certified for ALL n >= 24,218 > 55; but the main theorem also needs kappa >= 0.05 there, which is certified only from n0 (R6; 84,590/95,001 with refinements). So the kappa < 0.05 regime is NOT the binding constraint for n0: it would allow n0 ~ 2.4e4.
* Extension in kappa: with kappa_max = 1/10, 1/5, 3/10 the inequality (a) reads M >= 0.171, 0.271, 0.371 at n0 against M = 0.4727 (`out_kmax.txt`); (b) needs 0.5 - kappa_max - g > e/q: fine. So the proof is an independent argument for the dossier's boxes with kappa < 0.3 at n0 (for kappa_max >= 0.3 additionally the T window bottoms and I must be re-checked; not done).
* For n < 24,218: nothing certified here (atom 799/q is too large). Constants that could be improved: c_T = 400 instead of 799 (R6 says provable), J exact 453, finer g, e = 2^{W2(n)} (R6 s3.4). Not pursued. Theorem B + Theorem 1 cover k <= U2(n)/4 (vanishing fraction of 0.05q). Empirically (Section 8) no failure for n in [1000, 20000], k < q/20.

## 6. Why the adversary "units of tiny rho" does not matter below P_7

The bulk model lets the adversary pick the k lowest-rho units; Q_U(kappa) -> 1/2 as kappa -> 0 and u* is only guaranteed rho >= 1/2. In the present strategy NOTHING depends on rho(u*) beyond rho(u*) >= 1/2: the defect needs q rho(u*) > r + 2^w (true with room 0.46 q), and every demand touching a bridge has LB >= q/2 - D_E - e = 0.40q at n0 while there are at most gq + 3 + r < 0.06 q inserted demands. The only place where the distribution of rho enters is the T-list, certified in 4.3.

## 7. n >= P_7 = 37,182,145 (Z2 = {rho < 1/2} nonempty): what changes, and the new lemma

Inherited from R5 (unaudited, STATE Update 12 item ii): discard x <= D lowest-rho vertices of L = T_A u U (adaptive delta_D, Lemma 2.1), keep the rest; tail demands (a socket in kept Z2, <= 24 eps_2 q = 3.48e-5 q of them) form a good list Theta (Prop 2.4, needs (T*)); Prop 2.6 shows Delta_b >= 24 eps_2 q pays for Theta and for the discards (net -x). In the present strategy the discard changes a to a' = a - x_T, k to k' = k - x_U, r to r + x_T:
* j' = max(1, m + 1 - a') <= r + x_T + 1 <= k' (because x <= D, as in R5 Lemma 1.7), t' = m + 1 - j' in [1, a'].
* top' range widens to [1 - 2 kappa_max - 2g, 1]; `out_cert_140317_kmax10.txt` (kappa_max = 1/10) gives the same M = 26/55, and M is q-monotone.
* Links: j' - 1 <= r + x_T, so D_E + links <= k - 1 + x_T <= 2k. (S1) becomes (M - g - 1/10 - 3.5e-5) q >= 518 + 4^W, true by orders of magnitude (q >= 6.2e6, 4^W/q <= 7e-4).
* Demands with a kept Z2 socket are removed from the base (sublist) and re-added as tail demands (Lemma 1.3a, R5 Prop 2.6); each vertex is a socket of <= 2 demands (our cycle has this property).

**Lemma S7 (new; closes R5 s4.1 for kappa < 0.05).** u* can be chosen so that tau_def exists, even if every kept unit is in Z2.
Proof. If some kept unit u has rho(u) >= 1/2, take u* = u: #{tau in T_A', gcd = 1} >= q/2 - 2^w - r - x_T - ... >= q/2 - 0.1 q - e > 0. Otherwise all kept units, hence (the discarded ones have smaller rho) all k units, lie in Z2 with rho <= rho* := max over kept units < 1/2. Theorem R (alpha = 70): k <= n B(rho*, 70) <= 6 q beta (2 rho*)^70, beta = 1.46e-6, and 6 beta 2^70 rho*^69 <= rho*/10 for all rho* <= 1/2 (needs rho*^68 <= 0.1/(6*1.46e-6*1.18e21) = 9.7e-18, i.e. rho* <= 0.56). So r + x_T <= 2k <= q rho*/5. By (T*) and rho* > delta_0: 2^w <= e(n) <= 0.233 q delta_0^2 <= 0.117 q rho* (using the ratio >= 8.6 of R5 Lemma 2.5). Hence #{tau in T_A', gcd(tau, u*) = 1} >= q rho* - q rho*/5 - 0.117 q rho* > 0. tau_def may itself lie in Z2: it is then simply one more kept Z2 vertex (socket of one demand), already counted in |Theta| <= 24 eps_2 q. QED
Status: relies on R5 Props 2.4/2.6, Lemma 2.1, (T*) as stated there. k = 1 for n >= P_7: covered by Theorem 1 (no assumption on rho(u)).

## 8. Numerics (actual cycles; `sim_small.py`)

Construction exactly as Section 3 (j = max(1, m+1-|T_A|), u* and bridges = the lowest-rho units of the adversarial set "k lowest-rho units" (bridgemode `light`), or heaviest/random; tau_def = LIGHTEST-rho unit-coprime T; block = heaviest t-1 interleaved; adversary deletes the heaviest-rho T (r up to k-1) and the heaviest-rho E, S elements; m in {1, 2, |T|/2, a, a-1, q, q-1, random}; k in {1,2,3,5,10,20,50,100,200, 0.02q, 0.049q}). Degrees of every demand are computed EXACTLY by inclusion-exclusion over the primes of the two sockets, Lemma G (sorted degree >= rank) is checked and the SDR is built greedily in that order; the resulting cycle is verified independently (distinct, in A, consecutive gcd = 1, length 2m+1).
(m-instances per run: each instance is one (n, k, r-mode, D-split, m); instances = random draws; see `out_sim_*.txt`)
| n range | bridges | instances | verified cycles | failures | min Lemma-G slack min_i(deg_(i) - i) |
|---|---|---|---|---|---|
| 1,000-20,000 (k < 0.05q enforced) | light | 200 | 200 | 0 | 214 |
| 20,000-100,000 | random | 100 | 100 | 0 | 3,108 |
| 100,000-160,000 | light | 120 | 120 | 0 | 13,781 |
| 140,317 (= n0) | light | 60 | 60 | 0 | 18,810 (0.80 q) |
| 100,000-300,000 | light | 80 | 80 | 0 | 14,335 |
| 100,000-300,000 | heavy | 80 | 80 | 0 | 14,013 |
| 300,000-400,000 | light | 8 | 8 | 0 | 48,413 |
Total 648 instances, 648 explicit cycles built and independently verified, 0 failures, 0 Lemma-G violations, k from 1 to 0.049q (k = 2,3,5,10,20,50,100,200 included at every n). (A first run on [1000,20000] before the k < q/20 filter was added had one 'failure' at n = 1701, k = 200 = 0.7q, outside the regime; its output file was deleted.) Not done: n up to 1e6 (python too slow for the greedy SDR at that size; n <= 4e5 covered).

## 9. Assumptions and honest caveats

1. Everything in Section 2 is inherited and not re-proved here: (H-CRT) with C = 799 (R6, exact sieve), Lemma 1.8 (R5), Lemma 1.4 (R5), pool counts (R6, tested 3000+4000 random). The Lemma-C step "heaviest by cert" uses cert, so ties are arbitrary (harmless).
2. M is a continuum-model margin; the passage to real vertex lists is Lemma 1.8 (J + 2 <= 515) plus grid mismatch (g q + 3). The grid cover of (top, l) is proved in 4.2 (monotone cover by top' <= top, l' <= l).
3. M(q) q-monotonicity is the same argument as R6 Lemma 2.4 (sketch-level: atoms only); I checked the values at 11 sizes of n (24,218 ... 140,317), all consistent with monotone growth.
4. e(n) = 4^W(n) with W = max number of primes >= 5 dividing a number <= n (R6 s3); omega(g) <= 2W.
5. n >= P_7: conditional on R5's tail machinery (unaudited) and Lemma S7 above.
6. k < q/20 is used only through D_E + r <= k - 1 < q/20 and top >= 1 - 1/20 - 1/(3q); kappa up to 0.3 passes numerically at n0 (Section 5), so a boundary effect at 0.05 is excluded.
7. The simulation tests the SUFFICIENT Lemma-G strategy on adversarial instances; it is evidence, not proof. The adversary is a heuristic (lowest-rho units, heaviest deletions); T3/T5 observed that the rho-ordered adversary need not be the true worst case, but Section 4 does not depend on adversary form (it bounds every instance).
