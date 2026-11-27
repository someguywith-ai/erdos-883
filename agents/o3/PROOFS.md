# O3 (round 5): strip theorem for n >= 82,558, and the Z2 lemma for n >= 37,182,145

Scripts (all in `agents/o3/`):

| file | what it does |
|---|---|
| `strip_o3.py` | exact Fraction strip margin `M_s(q)`, defect-existence check, full inequality (A.6), strip-box enumeration |
| `least_n.py` | bisection for the least n at which (A.6) and the defect check hold (`out_least_n.txt`) |
| `z2_check.py` | mpmath.iv checks of every Part B inequality at n = P7, 4e7, 1e9, 1e12, plus the analytic step (`out_z2_check.txt`) |
| `out_strip_ineq.txt`, `out_margin_check.txt` | outputs |

Notation is that of R5 `PROOFS.md` and R6 `N0.md`.

- `q = n/6`, `g = 1/200`, `h = 1/20`.
- `L = T_A ∪ U`, and `D = D_E + D_S = k - 1 - r`.
- `cert(x) = max(1/2, (9/10) rho_31(x))`, and `cert := 1/2` on `Z1 ∪ Z2`.
- `Z2 = {rho < 1/2}`.
- `P7 = 37,182,145`.
- `e(n) = min(2^{W2(n)}, 4^{W(n)})`. Both are valid inclusion-exclusion bounds (S2 section 5).
- Atoms: `a_U = 6 eps_tot + 533/q`, `a_T = 6 eps_tot + 799/q`, with `eps_tot = 6.1e-6`.
- `beta = 1.46e-6 >= B(1/2,70)`, and `eps_2 = 1.4513e-6 >= f(1/2)` (T2b).

---------------------------------------------------------------------------

## 0. Summary

**Part A (strip).**
R5's strip theorem holds for every `n >= 46,440`, so in particular for every `n >= 82,558`.

1. At n0 = 82,558 the exact continuum strip margin is
   $$M_s(q_0) = 863/3025 = 0.285289 .$$
2. The slack in the main inequality at n0 is
   $$0.13986\,q = 1924 \text{ demands}.$$
3. The least n is 46,440. At n = 46,439 the inequality fails by 0.02 demands.
4. All 19 strip boxes have
   $$D \le q/20 - 1 .$$
   The case `D > q/20` never occurs in a strip box, so it needs no handling.

Corrections to R5 Section 3 (none of them changes a conclusion):

- (A-i) Lemma 1.8 needs `N = kappa q` to be an integer, and Theorem 3.1 applies it with `N_U = floor(kappa_U q)`. Fixed with an offset (Lemma A.2).
- (A-ii) Making the T-base dominate the model needs `kappa_T q >= r'' + 1/3`. With one forced vertex this allows `kappa_T - kappa_U = 2g`, which R5's grid `{0, g}` does not cover. The grid is extended to `{0, g, 2g}`. This does not change the minimum at n0 (it is attained at offset 0). It does lower the value at 140,317, from 0.3192 to 0.3151.
- (A-iii) The interface (H-def) "at most 10 special demands of LB >= 0.1q, and the defect edge exists" was not proved for the strip. It is proved here (Lemma A.4, an exact check).
- (A-iv) R5's "any m" claim also needs a fallback `(j, t) = (m, 1)` when `t = 0` and a U-U defect does not exist. That fallback is given here.

**Part B (Z2 lemma, n >= P7).**
The full proof is in Section B.
- No step of R5's Lemma 2.1, Prop 2.4 or Prop 2.6, or of S1's Lemma S7, is false.
- One accounting item is missing from R5 Prop 2.6. When discards force `j > k'` or `t > a'`, extra vertices must be inserted. Their lower bound is guaranteed only through S2's bound rule and a grid-separation fact (Lemma B.5). It costs +1 in the requirement `Delta_b >= 2c(1/2) + 1`. This +1 is absorbed for `q >= 5.92e6`, by the gap between `tau = 3.5e-5` and `24 eps_2 = 3.4831e-5`.
- Side remark: `cert_s2.py` hard-codes `W = 5` in the existence threshold. This transfers to all n by monotonicity (B.4, step 4).

---------------------------------------------------------------------------

## PART A. The diagonal strip for n >= 82,558

### A.1 Which instances are strip instances

The S2/R6 grid has boxes `[a, a+h] × [b, min(b+h, a+h, 1)] × [c, c+h]` with:
- `0 < a < 2`;
- `b < min(a+h, 1)`;
- `c < 1`.

A box is a strip box iff `jhi0 < jlo0`, where `jlo0 = max(0, mu_hi - (1 - rho_hi))` and `jhi0 = min(kappa_lo, mu_hi)`.

**Lemma A.1.** The strip boxes are exactly the 19 boxes with `b = a`, `c = 19/20` and `a ∈ {1/20, ..., 19/20}`. Every real instance `(k, r, m)` in a strip box satisfies the following.
1. `D = k - 1 - r <= h q - 1 < q/20`.
2. `k <= q`.
3. `0.95 q <= m <= floor(q)`.

*Proof.*
1. We need `kappa_lo < mu_hi - 1 + rho_hi`.
2. If `a >= 1`, then `rho_hi <= 1` and `mu_hi <= 1` make this impossible.
3. If `a < 1` and `b <= a - h`, then `rho_hi <= a`. This forces `mu_hi > 1`, which is impossible.
4. If `b = a`, then `rho_hi = a + h`, and the condition becomes `mu_hi > 1 - h`, that is, `c = 19/20`.
5. The `a = 0` box belongs to the regime `kappa < 0.05` and is handled by S1.
6. A real instance in the box has `kappa <= a + h` and `rho_T = r/q >= a`. So `D <= (kappa - rho_T) q - 1 <= hq - 1`. ∎

Machine check: `strip_o3.py boxes` prints 19 boxes, all with `b = a` and `c = 19/20`, and `max(kappa_hi - rho_lo) = 1/20`.

**Answer to "what handles the strip when D > q/20".** Nothing has to. Such instances lie in non-strip boxes, which are covered by the bulk and explicit-defect certificate. In a strip box, `D <= q/20 - 1` always holds. R5's set
$$\mathcal S = \{k \le q,\ D \le q/20,\ \text{any } m\}$$
therefore contains every strip-box instance. The fallback in A.4 also makes "any m" correct.

### A.2 Tools (R5 Lemmas 1.1-1.7 used as stated; Lemma 1.8 used in the following offset form)

**Lemma A.2 (discretisation with offset).** Let:
- `Q` be nondecreasing and left-continuous, with at most `J` discontinuities;
- `W > 0` and `N = floor(W q)`;
- `lambda = W - N/q`, which lies in `[0, 1/q)`;
- `x_i = Q(lambda + i/q)` for `1 <= i <= N`.

Let `P(x)` be the list of heavy/light interleave pair products of `x`. Then for every `w`:
$$\#\{p\in P(x):p\le w\}\le 2q\,\big|\{s\in(0,W/2]:\ Q(s)Q(W-s)\le w\}\big| + J + 2 .$$

*Proof.*
1. Write `phi(s) = Q(s) Q(W - s)`.
2. `B_i = x_i x_{N-i} = Q(lambda + i/q) Q(W - i/q) >= phi(i/q)`.
3. `A_i = x_{N+1-i} x_i >= Q(i/q) Q(W - i/q + 1/q) >= phi(i/q)`.
4. All indices satisfy `i/q <= N/(2q) <= W/2`.
5. So the count is at most `2 · #{i : i/q ∈ (0, W/2], phi(i/q) <= w}`.
6. Each discontinuity `c` of Q gives exactly one breakpoint of `phi` in `(0, W/2]`, namely `c` or `W - c`. Only one factor jumps there, so `phi` takes the value of one side and the sublevel set has no isolated points.
7. Hence the sublevel set is a union of at most `(J+2)/2` intervals. An interval of length `ℓ` contains at most `qℓ + 1` lattice points. ∎

This repairs gap (A-i): R5 applied Lemma 1.8 with `N_U = floor(kappa_U q) ≠ kappa_U q`.

**Lemma A.3 (real vectors dominate the offset model).**
(a) Let `U''` be any set of units, of size `k''`, with `k'' >= kappa_U q`. If its cert values satisfy `u''_(i) >= Q_U(i/q)` for all i (Lemma C), then the top `N_U = floor(kappa_U q)` of `U''` satisfy
$$y_i \ge Q_U(\lambda_U + i/q), \qquad \lambda_U = \kappa_U - N_U/q .$$
(b) Let `T''` be a subset of T of size `a''`, satisfying `t''_(i) >= Q_T(i/q)`, with `a'' >= (1 - kappa_T) q`. Then the same holds for its top `N_T = floor((1 - kappa_T) q)`, with `lambda_T = 1 - kappa_T - N_T/q`.

*Proof.*
1. The i-th smallest element of the top `N` has rank `k'' - N + i` in the whole set.
2. Since `k'' >= kappa_U q = lambda_U q + N`, this rank is at least `lambda_U q + i`.
3. Q is monotone, which gives the bound. Part (b) is identical. ∎

Hypothesis (b) needs care, and this is gap (A-ii).
1. `|T| = floor((n+3)/6) >= q - 1/3`.
2. So `a'' = |T| - r'' >= q - 1/3 - r''`, where `r''` counts deleted, discarded and forced T-vertices.
3. Hence (b) holds as soon as
   $$\kappa_T q \ \ge\ r'' + 1/3 .$$

### A.3 The strip model and its exact margin

For `kappa_U = i g` and `kappa_T ∈ {kappa_U, kappa_U + g, kappa_U + 2g} ∩ [0, 1]`, the model list in q-units consists of:
- the U pairs `3 Q_U(s) Q_U(kappa_U - s)`, with weight 2 per unit of s on `(0, kappa_U/2]`;
- the T pairs `2 Q_T(s) Q_T(1 - kappa_T - s)`.

The quantiles are left inverses of the cumulative bounds with atoms at the real q. The margin is
$$M(\kappa_U,\kappa_T)=\inf_v\big(v-\mathrm{Mass}(v)\big),\qquad M_s(q)=\min_{\text{grid}}M .$$

| n | `M_s(q)` (exact) | argmin |
|---|---|---|
| 46,440 | 2039/9625 = 0.211844 | i = 51, offset 0 |
| **82,558** | **863/3025 = 0.285289** | i = 48, offset 0 |
| 140,317 | 22527/71500 = 0.315063 | i = 48, offset 2g (R6's grid `{0, g}` gave 0.319195) |
| 187,891 | 41/121 = 0.338843 | i = 43, offset 0 |
| 355,617 | 8867/26125 = 0.339407 | i = 48, offset 0 (reproduces R5 exactly) |

Further facts:
- `M_s(q)` is nondecreasing in q. A smaller atom lowers `F` pointwise, which raises Q, every piece value and the margin. The windows do not depend on q.
- `J_U = J_T = 451`: there are 452 distinct cert values, counting the atom value 1/2.
- So
  $$\Delta_{disc} = J_U + J_T + 4 = 906 .$$
- R5's `strip_atom.py` used the right inverse (`bisect_right`). At piece midpoints this gives the same values, so the continuum margin is unchanged. The 355,617 value matches.

### A.4 Defect existence in the strip

**Lemma A.4.** In the strip, after the discard of Part B (`x <= D` vertices of L with `rho < delta_D`), let:
- `U'` be the kept units, with `k' = |U'|` and `kappa' = k'/q`;
- `T_A'` be the kept T-vertices, with `a' = |T_A'|`;
- `u*` be a cert-heaviest vertex of `U'`, chosen outside Z2 when there is a choice.

Then:
(i) `u* ∉ Z2`, and `rho(u*) >= cert(u*) >= Q_U(kappa')`;
(ii) if `t >= 1`, a TU defect partner `tau_def ∈ T_A'` with `gcd(tau_def, u*) = 1` or a UU defect partner `u' ∈ U' \ {u*}` exists;
(iii) if `t = 0`, either a UU partner exists, or the TU partner exists and `(j, t) = (m, 1)` is feasible.

*Proof.*
1. **(i).** We have `k' >= k - x >= 0.05 q - c(1/2) > c(1/2) >= |Z2 ∩ L|`, so `U'` contains a non-Z2 vertex.
2. If the maximal cert in `U'` is attained outside Z2, then `u*` is chosen there.
3. Otherwise every vertex of maximal cert is in Z2, so the maximal cert is 1/2 and every element of `U'` has cert 1/2. If all of them were in Z2, `U'` would have at most `c(1/2)` elements, a contradiction. So some non-Z2 vertex has cert 1/2 = the maximum, and it is chosen.
4. For non-Z2 vertices `cert <= rho` (R5 section 1.0). By Lemma C, the `k'`-th smallest cert in `U'` is at least `Q_U(k'/q)`.
5. **Deletion count.** `r + x_T = k - 1 - D + x_T <= k' - 1 + (x - D) <= k' - 1`.
6. **TU count.** The number of `tau ∈ T` coprime to `u*` is at least `q rho* - 2^{omega}/2 - 1/3`, where `rho* = rho(u*)`. (Odd `f <= floor(n/3)`; each Möbius term errs by at most 1/2.) Remove the `r + x_T <= k' - 1` deleted or discarded vertices. A partner exists if
   $$Q_U(\kappa') - \kappa' \ \ge\ e/(2q).$$
7. **UU count.** The number of units `<= n` coprime to `u*` is at least `2q rho* - (2/3) 2^{omega}`. (The units are closed under multiplication by d coprime to 6, and `|units_N| = N/3 + theta` with `theta ∈ [-1/3, 2/3]`.) There are at most `2q + 2/3` units, so at most `2q + 2/3 - k'` of them lie outside `U'`. Remove also `u*` itself. A partner exists if
   $$\kappa' - 2(1 - Q_U(\kappa')) \ \ge\ (e+3)/q .$$
8. **Exact check** (`strip_o3.py defect`). On each piece of `Q_U`:
   - the TU slack is decreasing in `kappa'` and the UU slack is increasing;
   - so the minimum of their maximum lies at the crossing point or at an endpoint.

   With atoms at `q0 = 82,558/6`, and using `e/q = 256/q0`, which is the supremum of `e(n)/q` over `n >= 82,558`:
   $$\min_{\kappa'\in(0,1]}\max(\text{TU slack},\text{UU slack}) = 29531/206395 = 0.14308 > 0 ,$$
   $$\min_{\kappa'\in[0.95,1]}\text{UU slack}=0.62529 > 0 .$$
   At `n = 46,440` the two values are 0.13214 and 0.61065. Both slacks only grow with q, because the atoms shrink and `e/q` is at most its value at n0.
9. **(iii).** If `t = 0`, then `j = m + 1 <= k'`. In a strip box `m + 1 > 0.95 q`, so `kappa' > 0.95` and UU holds.
10. For general m with `t = 0` and UU failing, step 8 shows that TU holds. Then use `j = m` (drop the lightest bridge, which by P2 gives a sublist) and `t = 1` (`tau_def` alone).
11. This is feasible because `a' >= |T| + 1 - k' > 0`, since `k' <= q`. ∎

`tau_def` or `u'` may lie in Z2. Then its demands are tail demands (Part B), and the defect edge itself is not a demand.

### A.5 The construction and the special demands

Choose:
- `j = min(k', m+1)` and `t = m + 1 - j`. This is feasible by R5 Lemma 1.7: `k' + a' >= |T| + D + 1 - x >= m + 1`.
- the shape:
  - **TU** if `t >= 1` and the TU partner exists;
  - **UU** otherwise;
  - the fallback `(m, 1)` of A.4(iii) if needed.
- the forced vertex `f`: `tau_def` (TU) or `u'` (UU). Let `f_U, f_T ∈ {0, 1}` with `f_U + f_T <= 1`, and:
  - `U'' = U' \ {u'}`, with `k'' = k' - f_U`;
  - `T'' = T_A' \ {tau_def}`, with `a'' = a' - f_T`;
  - `r'' = r + x_T + f_T`.
- the bridges `J = {u'}^{f_U} ∪ top(j - f_U)` of `U''`, and the block `B = {tau_def}^{f_T} ∪ top(t - f_T)` of `T''`.

Write `J°` and `B°` for these top parts.

Cycle shapes (they are vertex-counted; all have `2m+1` vertices):
- **TU:** `u* - tau_def - [T path of B] - pad - [bridge path of J] - u*`.
- **UU with T:** `u* - u' - e - [T path of B] - pad - [bridge path of J°] - u*`.
- **UU without T:** `u* - u' - [bridge path] - u*`.

**Grid parameters:**
$$\kappa_U = g\lfloor k''/(gq)\rfloor ,$$
$$\kappa_T = \max\big(\kappa_U,\ g\lceil (r''+1/3)/(gq)\rceil\big).$$

**Facts used in the proof:**
1. `kappa_T - kappa_U ∈ {0, g, 2g}`.
   - We have `kappa_U q > k'' - gq`.
   - Either `kappa_T = kappa_U`, or `kappa_T q < r'' + 1/3 + gq`.
   - So `(kappa_T - kappa_U) q < r'' - k'' + 1/3 + 2gq = (x - D - 1 + f) + 1/3 + 2gq <= 1/3 + 2gq < 3gq`, because `gq > 1/3` (q > 67).
   - This is why the grid needs the offset `2g`.
2. `kappa_T <= 1`: `r'' + 1/3 <= k'' - 1 + f + 1/3 <= q`.
3. Lemma A.3 applies: `k'' >= kappa_U q` and `a'' >= q - 1/3 - r'' >= (1 - kappa_T) q`.
4. **Base and extras (R5 Step 2 with the offset).**
   - If `|J°| >= N_U`, the base is the top `N_U` of `J°`.
   - Otherwise the base is all of `J°`, and P2 applies with `s = N_U - |J°|`.
   - The T side is handled the same way.
   - `u*` is the heaviest vertex, so it is `H_1`, an endpoint of the base interleave. The extras (the lighter part of `J°` and `B°`) go as one run at the other end.
5. **Extras count.**
   - `e_U = (|J°| - N_U)^+ < gq + 1`.
   - If `j = k'`: `e_T = (|B°| - N_T)^+ < kappa_T q - k' - f_T + 2`.
     - This is `< 2` when `kappa_T = kappa_U`.
     - Otherwise it is `< r + x_T + 1/3 + gq - k' + 2 <= gq + 4/3`, using `r + x_T - k' <= -1`.
   - If `j = m + 1 < k'`, then `t = 0` and `e_T = 0`.
   - Hence `e_U + e_T < 2gq + 3`, and the run insertions add at most `e_U + e_T` pairs.
6. **Special demands.**
   - TU: `(tau_def, next)` and the pad.
   - UU with T: `(u', tau_1)` and the pad.
   - UU without T: the link `(u', last)`.
   - The fallback adds at most 2 more.
   - So `s_O <= 4`. I keep R5's reserve `s_O = 10`.
7. **Lower bounds for inserted demands.** Each one has `LB >= 2q · (1/2)(1/2) - D - e = q/2 - D - e`, when both sockets are outside Z2. Otherwise it is a tail demand.

### A.6 The inequality and the least n

As in R5 Step 4, the core is `Delta_0'`-good, and Lemma 1.4 needs:
$$\Delta_0' := M_s(q)\,q-\Delta_{disc}-e(n)-D\ \ge\ s+\tau q,\qquad I:=q/2-D-e(n)\ \ge\ s+\tau q,$$
$$s = 2gq + 3 + 10,\qquad D\le q/20,\qquad \tau = 24\varepsilon_2 = 3.4831\cdot10^{-5}. \tag{A.6}$$

Together with Lemma A.4, these are all the conditions.

Exact values (`out_strip_ineq.txt`):

| n | e | `Delta_0'/q` | `(s + tau q)/q` | slack (first inequality) | `I`-slack | defect min |
|---|---|---|---|---|---|---|
| 46,439 | 256 | 0.011712 | 0.011714 | **-0.02 demands (FAIL)** | 0.405 q | 0.132 |
| **46,440** | 256 | 0.011715 | 0.011714 | +0.0042 demands | 0.405 q | 0.132 |
| **82,558** | 256 | **0.150840** | 0.010980 | **1924.4 = 0.13986 q** | 0.4204 q | 0.143 |
| 187,891 | 512 | 0.243561 | 0.010450 | 0.23311 q | 0.4232 q | 0.145 |

**All n >= 82,558 at once.** Divide the first inequality of (A.6) by q:
$$M_s(q) - 0.06 - \tau\ \ \ge\ \ \frac{919}{q} + \frac{e(n)}{q}.$$

1. The left side is at least its value at q0, because `M_s` is nondecreasing.
2. `919/q` is decreasing.
3. The supremum of `e(n)/q` over `n >= 82,558` is `256 · 6/82,558 = 0.018605`, attained at n0. The other candidates are:
   - 0.016350 at the W2 jump 187,891;
   - 0.005515 at 1,113,959;
   - `6 · 4^w/P_w <= 0.0152` for `n >= P_6 = 1,616,615`, which is decreasing in w because `p_{w+1} > 4`.
4. So the n0 row bounds every `n >= n0`.
5. The defect check uses the same supremum.
6. The second inequality has slack at least 0.42 q.

**Least n.** On `[33,649, 187,891)` the bound `e = 256` is constant, so the predicate is monotone in n. Bisection (`least_n.py`, `out_least_n.txt`) gives
$$n_{strip} = 46{,}440 \ \le\ 82{,}558 .$$

The value 46,440 depends on the reserve `s_O = 10`. With the enumerated `s_O = 4` it would be slightly lower.

**Theorem A (strip, n >= 46,440).** Assume the inherited inputs below. Then for every instance in the 19 strip boxes, the demand family of A.5 satisfies Lemma G, so `C_{2m+1}` exists.

Inherited inputs:
- (H-CRT) with C = 799 (R6);
- Lemma C, and R5 Lemmas 1.2-1.7;
- T2b's Rankin constants;
- for `n >= P7`, Part B (tail list `Theta`).

---------------------------------------------------------------------------

## PART B. The Z2 lemma: n >= P7 = 37,182,145

### B.1 What is used (exact list)

| label | statement | source |
|---|---|---|
| (R) | for `0 < delta <= 1/2`, `#{x <= n unit (resp. in T) : rho(x) <= delta} <= n B(delta,70) <= 6 q beta (2 delta)^70`; and `#{rho < 1/2} <= 6 eps_2 q` per population | T2b (mpmath.iv), R5 (H-R) |
| (P7) | `rho(x) < 1/2` implies x has >= 7 distinct primes >= 5, so x >= P7 (units) or x >= 3·P7 (T) | R5 Lemma 1.9a |
| (pool) | coprime counts: E: `2q rho(g) - (2/3) 2^w`; evens: `3q rho(g) - 2^w`; T: `q rho(g) - 2^w/2 - 1/3`; units: `2q rho(g) - (2/3) 2^w`; `rho(ab) >= rho(a) rho(b)`; `2^{omega(g)} <= e(n)` | R5 Lemma 1.6, R6 section 3.1, S2 section 5, A.4 above |
| (C) | Lemma C: cumulative cert bound with atoms gives `y_(i) >= Q(i/q)` | R1 section 6.2, R6 section 2.3 |
| (G), (1.3), (1.4) | Lemma G; monotone operations; the combination lemma | R5 section 1.1 |
| (P2) | removing the lightest vertices gives a dominated sublist | R5 Lemma 1.5(b) |
| (Slack) | `|T_A| + k - (m+1) >= D` | R5 Lemma 1.7 |
| (★) | for all `n >= n0`, the bulk/explicit-defect list (all O(1) modifications included) is `Delta_b`-good with `Delta_b = Mq - e - RES >= tau q`, where `tau = 3.5e-5` | R6/S2 certificate (n0 = 82,558) |
| (BR) | S2's bound rule: a tight option (model `j = kappa_lo`, resp. `t = 1 - rho_hi`) is used only if `1/2 - dE >= 1/5` (resp. `3/4 - dE - dS >= 1/5`) | `agents/s2/cert_s2.py`, `eval_option` |
| (S1) | the `kappa < 0.05` strategy and inequality (S1) | S1 SMALLK.md sections 3-4 |

**How the placeholder atom interacts with Z2 vertices.**
1. Every Z2 vertex is given `cert = 1/2`.
2. It is counted in the atom `6 eps_tot q` at value 1/2. Here `eps_tot = 6.1e-6 >= eps_t + eps_2 = 6.0836e-6`. The CRT error `c_U` (resp. `c_T`) is in the same atom.
3. So `#{x : cert(x) <= y} <= q F(y)` holds for all y with the Z2 vertices included, and Lemma C gives rank domination for the cert-sorted vectors including Z2.
4. Hence every model-domination statement (bridges = top-j, block = top-t, Lemma A.3) remains true in cert values.
5. What fails for a Z2 vertex v is only `cert(v) <= rho(v)`. So the real lower bound of a demand with socket v may be below its model value.
6. Such demands are removed from the dominated list (a sublist, by (1.3a)) and re-inserted as tail demands `Theta`.
7. Discarded vertices have `rho < delta_D <= 1/2`, so they are in Z2 and have the minimal cert 1/2. Removing them from the bottom of a cert order keeps the vectors dominating the model (the i-th smallest can only rise). And for `j <= k'`, `t <= a'`, the top-j and top-t are unchanged.

### B.2 Adaptive discard

**Step 1.** Let `c(delta) = #{x ∈ L : rho(x) < delta}` and
$$\delta_D=\max\{\delta\in(0,1/2]: c(\delta)\le D\}=\min\big(1/2,\ \rho_{(D+1)}\big),$$
where `rho_(i)` is the i-th smallest rho in L, and `delta_D = 1/2` if `|L| <= D`.

Discard `X = {x ∈ L : rho(x) < delta_D}`, and let `x = |X| = x_U + x_T`.

**Step 2 (facts).**
(a) `x = c(delta_D) <= D`, and `X ⊆ Z2`.
(b) **D = 0:** then `delta_D = min(1/2, min_L rho) > 0` and `X = ∅`. Nothing in the proof divides by D or needs `D > 0`.
(c) If `delta_D = 1/2`, then no Z2 vertex is kept and `Theta = ∅`.
(d) If `delta_D < 1/2`:
   - `D < c(delta)` for every `delta ∈ (delta_D, 1/2]`;
   - hence `D < c(1/2) <= 12 eps_2 q`;
   - and for every kept vertex with `rho = s < 1/2`, letting `delta ↓ s` in `D < c(delta) <= 2 n B(delta,70)` gives
     $$D\ \le\ 12\,q\,B(s,70)\ \le\ 12\,q\,\beta\,(2s)^{70}.$$
(e) In all cases, `x <= c(1/2) <= 12 eps_2 q`, and the number of kept Z2 vertices is at most `c(1/2) - x`.

*Proof.* R5 Lemma 2.1. The only analysis used is the continuity of `B(·, 70)`. ∎

**Step 3 (Rankin floor).** Let
$$\delta_0(n)=\tfrac12(2n\beta)^{-1/70} .$$
Then every vertex of L has `rho > delta_0(n)`: by (R) the count of vertices with `rho <= delta_0` is at most `n beta (2 delta_0)^70 = 1/2 < 1`.

Numerical values:

| n | `delta_0` | true `min rho` over `x <= n` (= `rho(P_W)`) |
|---|---|---|
| P7 | 0.4676 | 0.4908 |
| 4e7 | 0.4671 | 0.4908 |
| 1e9 | 0.4461 | 0.4908 |
| 1e12 | 0.4042 | 0.4586 |

So `delta_0` is a valid, conservative floor.

### B.3 Tail demands and their lower bound

**Step 4.** `Theta` is the family of demands having a kept Z2 socket.
- Each vertex is a socket of at most 2 demands. The defect edge is a direct edge, not a demand, and T-link connectors are candidates, not sockets.
- Hence
  $$|\Theta| \le 2(c(1/2) - x) \le 24\,\varepsilon_2\, q = 3.4831\cdot10^{-5} q ,$$
  $$\#\{d\in\Theta:\ \text{some socket has }\rho\le s\}\ \le\ 24\,q\,B(s,70).$$

**Step 5.** For `d ∈ Theta`, let `s(d) = min rho` over the sockets of d. Then `s(d) ∈ [delta_D, 1/2)` and `delta_D < 1/2`. By (pool) and Step 2(d):
$$|X_d|\ \ge\ 2q\,s^2-e(n)-D\ \ge\ \ell(s):=2q\,s^2-12q\beta(2s)^{70}-e(n).$$
This holds for links (candidates E ∪ S, `3q rho rho'`) and for E-type demands (`2q rho rho'`). It uses the partner only through `rho >= s`.

**Step 6 (Prop 2.4, Theta is good).** The hypothesis is
$$(T^*)\qquad e(n)\ \le\ (2-144\beta)\,q\,\delta_0(n)^2\ \ (=1.99979\,q\delta_0^2),\qquad e(n)\le q/10 .$$

*Proof.*
1. `ell` is increasing, because
   $$\ell'(s) = 4qs - 1680 q\beta (2s)^{69} \ge qs\,(4 - 3360\beta) > 0 .$$
2. Fix v. If `v < ell(delta_0)`, then `N_Theta(v) = 0`.
3. If `v >= ell(1/2)`, then `N_Theta(v) <= 24 eps_2 q <= ell(1/2) <= v`. Here `ell(1/2) >= q/2 - 1.8e-5 q - q/10`.
4. Otherwise let `s_v ∈ (delta_0, 1/2)` satisfy `ell(s_v) = v`. Then `N_Theta(v) <= 24 q B(s_v) <= 24 q beta (2 s_v)^70`.
5. So it suffices that `36 q beta (2s)^70 + e <= 2 q s^2`.
6. Since `(2s)^70 <= 4 s^2` for `s <= 1/2`, it suffices that `e <= (2 - 144 beta) q s^2`. This follows from (T*), because `s > delta_0`. ∎

**Step 7 ((T*) for all n >= P7).**
1. We have
   $$e(n) \le 4^{W(n)} \le 4(n/5)^{\ln4/\ln7}.$$
2. We also have
   $$1.9997\,q\,\delta_0^2 = (1.9997/24)(2\beta)^{-1/35} n^{34/35}.$$
3. The ratio of the second to the first grows like `n^{0.25901}`.
4. Values (`z2_check.py`): 8.62 at P7, 11.1 at 1e8, 121 at 1e12, 1.4e4 at 1e20.
5. With the true `e = min(2^{W2}, 4^W)` the ratio is 1323 (P7), 1420 (4e7), 8098 (1e9), 8.3e5 (1e12).
6. `e/q <= 3.3e-4`.

The interval check of Step 6 on 4001 log-spaced values of s in `[delta_0, 1/2]` gives
$$\min_s\ \frac{\ell(s)-24qB(s)}{qs^2} = 1.99847\ (P7),\quad 1.99856\ (4\cdot10^7),\quad 1.99959\ (10^9),\quad 1.99979\ (10^{12}).$$

### B.4 Required vertices (defect endpoints) with rho < 1/2

**Step 8 (u*, bulk and strip boxes, kappa >= 0.05).**
1. Take `u*` = a cert-heaviest unit of `U'`, preferring vertices outside Z2.
2. By Lemma C, its cert is at least `Q_U(k/q) >= Q_U(kappa_lo)`. Discarded vertices sit at the cert minimum 1/2, so the heaviest vertex of `U` is kept unless all of `U` has cert 1/2.
3. Since
   $$F_U(1/2) = a_U + 2\,d_{1/2} \le 0.03884 \ (n_0),\qquad 1.9\cdot10^{-4}\ (P7),$$
   and this is less than `0.05 <= kappa_lo`, we get `Q_U(kappa_lo) >= Q_U(1/20) = 1728/2975 > 1/2`.
4. So `cert(u*) > 1/2`. This forces `u* ∉ Z2`, and therefore `rho(u*) >= cert(u*) >= rs`, where `rs` is the model's value.
5. **Conclusion:** in every bulk, explicit-defect and strip box, `u*` is never a Z2 vertex.

**Step 9 (tau_def, u', bulk).** The model picks the largest grid value x (resp. y) such that the q-unit surplus exceeds `THR = (2^5 + 2)/q`.
1. **If x > 1/2:** the vertices counted have `cert >= x > 1/2`. So they are outside Z2 and not discarded, and `rho(tau_def) >= x`, as the model assumes.
2. **If x = 1/2:** the counted set may contain discarded or Z2 vertices.
   - The surplus in q-units is nondecreasing in q (the atoms shrink), so it is at least its value at q0, which exceeds `34/q0`.
   - The real count after discards is therefore at least
     $$34q/q_0 - (2^{W(n)}+2) - x_T .$$
   - This is positive: 15,075 (P7), 16,227 (4e7), 4.1e5 (1e9), 4.1e8 (1e12). In general `2^{W(n)}/q` and `x_T/q <= 1.74e-5` are both negligible against `34/q0 = 2.47e-3`.
   - So `tau_def` can be chosen in `T_A'`.
   - If `tau_def ∈ Z2`, its one demand `(tau_def, next)` leaves the model list (a sublist) and joins `Theta`. It is already within the bound `|Theta| <= 2(c(1/2) - x)`, because `tau_def` is a kept Z2 vertex.
   - The same holds for `u'` (UU), with `x_U`.
3. **Side check, for every n >= n0** (also below P7): the hard-coded `W = 5` is safe.
   - The real requirement is `q · surplus > 2^{W(n)} + 2`.
   - The worst case is the W jump at 85,085, where `34 · 85,085/82,558 = 35.04 >= 2^5 + 2`.
   - At the later jumps `(2^w + 2)/P_w` is decreasing.

**Step 10 (u* in Z2: only the kappa < 0.05 regime, S1 Lemma S7, re-proved).** S1's strategy may take any `u*`.
1. Prefer a kept unit with `rho >= 1/2`. Then the T partner count is at least `q/2 - e/2 - 1/3 - (r + x_T)`. With `r + x_T <= k - 1 < q/20` this is positive.
2. **Empty case:** every kept unit is in Z2. Let `rho* = max rho` over the kept units, so `rho* < 1/2`.
   - The discarded units have even smaller rho, so all k units have `rho <= rho*`.
   - By (R):
     $$k\le 6q\beta(2\rho^*)^{70}\le 8.8\cdot10^{-6}q .$$
     So this case lies inside `kappa < 0.05` automatically, which is consistent with Step 8.
   - `r + x_T <= 2(k - 1)`, because `r <= k - 1` and `x_T <= D <= k - 1`.
   - Take `u*` with `rho = rho*`. Then
     $$\#\{\tau\in T_A':\gcd(\tau,u^*)=1\}\ \ge\ q\rho^*-12q\beta(2\rho^*)^{70}-e/2-1/3 .$$
   - Here `12 beta (2 rho*)^70 <= 24 beta rho* <= 3.5e-5 rho*`.
   - And `e/2 <= q delta_0^2 < q rho* delta_0 <= q rho*/2`, by (T*) and `rho* > delta_0`.
   - So the count is at least `q rho* (1/2 - 3.5e-5) - 1/3 > 0`.
   - The interval check gives a count of at least `0.99963 q rho*` at P7, rising to `0.99997 q rho*` at 1e12.
   - This step is simpler than S1's argument, which used "ratio >= 8.6". S1's argument is also correct.
3. `u*` (in Z2) is a socket of at most 2 demands: its link, or the pad when `j = 1`. These are tail demands with `s(d) = rho* >= delta_D`. Since `u*` is kept, `delta_D <= rho* < 1/2`, so Step 2(d) applies. The defect edge `u* - tau_def` needs no lower bound.
4. `k = 1` is also covered by Theorem 1, which makes no assumption on `rho(u)`.

### B.5 Discards against the model's j and t

**Lemma B.5 (grid separation).**
1. In the S2/R6 grid, `kappa_lo`, `rho_hi` and `mu_hi` are multiples of 1/20.
2. `jlo0` and `jhi0` are multiples of 1/20, and the 13-point j-grid has spacing at least `(1/20)/12 = 1/240` when `jhi0 > jlo0`.
3. Hence every option has either `j = kappa_lo` exactly (tight-U), or `kappa_lo - j >= 1/240`.
4. Likewise, either `t = 1 - rho_hi` exactly (tight-T), or `(1 - rho_hi) - t >= 1/240`.
5. (`TS = 0` in all S2 runs: `run_full.sh` does not set it.)

**Step 11.**
1. The real `(j_act, t_act)` differ from `(jq, tq)` by O(1) (S2, M4).
2. In a non-tight option, `k' - j_act >= q/240 - 2 - x_U > 0` and `a' - t_act >= q/240 - 2 - x_T > 0`, since `x <= 1.74e-5 q`. So the discards change nothing.
3. **Tight-U** (`j = kappa_lo`), with `j_act > k'`:
   - use `j' = k'` (drop the lightest bridges; by P2 a sublist) and `t' = t_act + (j_act - k')`;
   - at most `x_U` extra T-vertices are added;
   - this is feasible by (Slack): `k' + a' >= m + 1`;
   - the extras form one run at the end of the T path, adding at most `x_U + 1` pairs;
   - each pair has
     $$LB \ge 2q\cdot\tfrac14 - D_E - e \ge (1/2 - dE)\,q - e \ge q/5 - e$$
     by (BR), or it is a tail demand;
   - the T-link penalty `-t` of every link grows by at most `x_U`, which is a uniform shift (Lemma 1.3c).
4. **Tight-T** is symmetric:
   - at most `x_T` extra bridges are added;
   - each has `LB >= (3/4 - dE - dS) q - e >= q/5 - e`;
   - there is no shift.
5. Both cases cannot happen at once, by (Slack).

### B.6 Combination

**Step 12.** Apply Lemma 1.4 with:
- `Lambda`: the (★) list, shifted by `x_U <= x`, which is `(Delta_b - x)`-good;
- `Ins`: at most `x + 1` values, each at least `I_Z = q/5 - e`;
- `Theta`: good (Step 6), with `|Theta| <= 2(c(1/2) - x)`.

The conditions are:
$$\Delta_b - x\ \ge\ (x+1) + 2(c(1/2)-x)\iff \Delta_b\ \ge\ 2c(1/2)+1,$$
$$I_Z\ \ge\ 2c(1/2)+1 .$$

By (★), `Delta_b >= tau q`, and `2c(1/2) <= 24 eps_2 q`. So the first condition holds when
$$(\tau-24\varepsilon_2)\,q\ \ge\ 1\iff q\ge 5.92\cdot10^{6},$$
and `q >= 6.197e6` for `n >= P7`.

Values (`z2_check.py`):

| n | `(tau - 24 eps_2) q - 1` | `I_Z - 2c(1/2) - 1` |
|---|---|---|
| P7 | 0.046 | 1.24e6 |
| 4e7 | 0.125 | 1.33e6 |
| 1e9 | 27.1 | 3.3e7 |
| 1e12 | 2.8e4 | 3.3e10 |

The P7 row is tight only because it uses the minimum that (★) guarantees. The real bulk margin there is at least `M(q0) q - e - 16`. Since M is nondecreasing in q, this is at least `0.0167 q - 2064`, which is about `1.0e5`, against a need of 217.

**Strip (Part A) for n >= P7.**
- Lemma A.4 already uses `k'`, `a'` and `r + x_T <= k' - 1`.
- `u* ∉ Z2` by A.4(i).
- (A.6) carries the term `tau q`.
- Slack at P7: 1.39e6.

**S1 regime for n >= P7.** Inequality (S1') is
$$(26/55 - 1/200 - 1/10 - 3.5\cdot10^{-5})\,q \ge 518 + 4^W .$$
Its slack is 2.26e6 at P7, 2.43e6 at 4e7, 6.1e7 at 1e9 and 6.1e10 at 1e12. It already includes `Theta` and the discards, which double `D_E + r` to `2k`.

### B.7 Theorem Z2

**Theorem Z2.** Let `n >= P7`, and assume (★) at n, together with (R), (pool), (C), (BR) and R5 Lemmas 1.2-1.7. Then for every A with `|A| = f(n) + 1` and every `m <= floor(n/6)`, the following construction gives a family of demands satisfying Lemma G, hence `C_{2m+1}`:
1. the adaptive discard (B.2);
2. the box strategy:
   - bulk / explicit-defect: Steps 8, 9 and 11;
   - strip: Part A;
   - `kappa < 0.05`: S1 with Step 10;
3. tail demands re-inserted as `Theta`.

This holds in every case: `D = 0` or `D > 0`, k of any size including `k = 1`, and every vertex used being of either kind (`rho >= 1/2` or `rho < 1/2`).

### B.8 Flags (false or incomplete steps found)

1. **R5 Theorem 3.1, Step 4 (gap, now fixed).** Lemma 1.8 was applied with a non-integer `kappa_U q`. Repaired by Lemma A.2 (offset) together with `phi-tilde >= phi`.
2. **R5 Theorem 3.1, Step 1 (gap, now fixed).** "`N_T <= a'`" is true, but the T-base domination needs `a'' >= (1 - kappa_T) q`. Corrected definition:
   $$\kappa_T = \max\big(\kappa_U,\ g\lceil (r''+1/3)/(gq)\rceil\big).$$
   With it, `kappa_T - kappa_U` can be `2g`. The margin grid is extended accordingly. At 140,317 the minimum drops from R6's 0.319195 to 0.315063, with no consequence.
3. **R5 (H-def) for the strip (unproved, now proved).** Lemma A.4 proves it, with exact slack 0.143 and the `(m, 1)` fallback. R5's "any m" is correct only with that fallback.
4. **R5 Prop 2.6 (incomplete).** It omits the extra vertices that are needed when discards make `j > k'` or `t > a'`. Lemma B.5 and (BR) bound them. The requirement becomes `Delta_b >= 2c(1/2) + 1`, not `2c(1/2)`. This is harmless for `q >= 5.92e6`.
5. **S1 Lemma S7 (correct).** It is restated in Step 10 with a simpler bound. A cosmetic omission: the T pool count has an extra `-1/3`.
6. **The existence threshold in `cert_s2.py` uses fixed `W = 5` (harmless).** It transfers to all n by Step 9, because `(2^{W(n)} + 2)/n <= 34/n0` for all `n >= n0`.

No inequality checked here fails.

**What Theorem Z2 still rests on:**
- the n0 certificate (★) itself, including S2's runs and RES argument and the q-monotonicity sketch;
- T2b's two Rankin constants;
- the box cover (R1, S2).
