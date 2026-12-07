# P1 (round 6): a robust, fully exact n0 for the box regime of Erdős #883

**Result.** The box-regime certificate holds for every n >= 81,578 with M = 400 cells. Everything is in exact rational arithmetic. At n = 81,578 every box has a gap of at least 5.056 demands. Composed with the strip (O3) and the small-kappa regime (S1), this gives

$$\boxed{n_0 = 81{,}578}$$

for everything the S2/R6 certificate covers. The usual standing hypotheses still apply: the inherited lemmas, and O3's Z2 lemma for n >= P7.

All scripts and outputs are in `agents/p1/`. `p1core.py` is the exact model. `p1run.py` runs the full grid at one reference point. `p1bisect.py` bisects and scans. `w2tail.py` computes the W2/W breakpoints and the tail supremum. `s1_least.py` gives S1's exact least n. Outputs are in `out/`.

---------------------------------------------------------------------------

## 1. What is computed (exactly)

### 1.1 The model

The model is S2's `cert_s2.py` + `adj_margin.py`: R6/R2 explicit-defect model plus bulk model, CRT atoms `a_U = 6 eps + 533/q`, `a_T = 6 eps + 799/q` with `eps = 6.1e-6`, `SH = 4/q`, the existence threshold `(2^5+2)/q`, the S2 tight-option rule, the 13-point j grid, and `h = 1/20` (12,180 boxes, 19 strip boxes). It is re-implemented in `p1core.py`, using only `Fraction` and `int`.

The re-implementation reproduces O1's independent numbers bit for bit:
- n = 82,558, M = 200, box (3/5, 0, 19/20): gap +0.10284917 demands;
- n = 82,557, M = 200: gap -25.6997;
- n = 82,558, M = 400: gap +32.35207.

These gaps are in S2's max-RUNS form, defined below.

**Floats.** They are used in only one place: O1's float screen `scr_82558_M400.json` sets the ORDER in which options are tried. Every number reported here comes from exact evaluation. If the best hinted option of a box is below 60 demands, every option of that box (52 explicit + 13 bulk) is evaluated exactly. So for every box near the threshold the value is the exact maximum over all options. The "allowance-adjusted" margins are exact for every box, including the non-binding ones; O2 had noted that S2's were floats.

### 1.2 Conservative changes relative to S2

Both changes only REMOVE options.

1. **Cell Lemma hypothesis `N >= M`.** S2 never enforced it. An option is used only if every non-empty cell window has length at least `(M+2)/q` in q-units. The real window then holds `N >= ceil(len*q) - 2 >= M` elements.
   - At M = 400 this removes every option of the 65 boxes with `mu_hi = 1/20` (c = 0). There `j + t = 1/20 < 2*402/q`.
   - Those 65 boxes are certified with M = 200 instead (see 2.3). Their gaps are at least 10,125 demands.
2. **Per-box choice of M.** This is allowed because M is a proof parameter (Section 2).

### 1.3 The certified inequality

For a box and an option, the Hall list consists of items `(LB_i, w_i)`. The interior classes have weight `nb/M` or `t/M`. The end pairs have weight `u = 1/q`.

S2's Cell Lemma (d) is a statement for EACH threshold v:

$$\#\{\text{real demands with }LB\le v\}\ \le\ q\,\mathrm{Mass}(v)+q\,D+\mathrm{RUNS}(v)+C_0,$$

where:
- `D = (2nb+t)/M` for the explicit model (`nb/M + t/M` for UU with t = 0), and `D = (j+t)/M` for the bulk model;
- `RUNS(v)` is the number of maximal runs of `{c : LB_c <= v}`, summed over the 4 interleave chains;
- `C_0 = 6`.

The certified slack (q-units) is

$$G_{pv}(u)=\min_{v\in\{LB_i\}}\Big[v-\mathrm{Mass}(v)-(\mathrm{RUNS}(v)+C_0)u\Big]-D-(e+\mathrm{RES})u-\tau,$$

with `e = 2^{W2(n)}`, `RES = 16`, `tau = 3.5e-5` and `u = 6/n`. The gap in demands is `G_pv * q`.

S2 used the weaker form `G_mv`, which replaces `RUNS(v)` by `max_v RUNS(v)`. Clearly `G_mv <= G_pv`, and both are valid. I report both. The per-threshold form `G_pv` is the one the lemma actually states, and it is the one that makes the q-monotonicity proof work (Section 3).

---------------------------------------------------------------------------

## 2. The Cell Lemma for general M (M is a free proof parameter)

**Cell Lemma (S2, any even M >= 2).** Take a window of N real elements `y_1 <= ... <= y_N` with `N >= M`. Assume `y_i >= v_{c(i)}`, where `c(i) = ceil(iM/N)` and `v_1 <= ... <= v_M` is any nondecreasing family of lower-end quantiles valid for the window. Then for the heavy-first interleave and every threshold v, the number of real pairs with LB <= v is at most `q*Mass(v) + N/M + RUNS(v) + O(1)`. For the bridge family, whose interior has M-1 cells, the class excess is `2N/M`.

**Where M enters the proof.**
- (a)/(b) use only `M(i-1)/N < Mi/N <= c(i)`, which holds for every M and N.
- (c) the tiling `n_c = floor(cN/M) - floor((c-1)N/M)` gives `sum_{c in run} n_c < |run| N/M + 1`, for every M and N.
- (e) needs `(c'-1)(N-1)/(M-1) >= (c'-1)N/M`, which is `N >= M`. This is the only constraint linking M to the data.

**Choice of M.**
- Nothing else depends on M: not the atoms, not the j grid, not the box size. The certificate is a separate statement for each box and each option.
- So M may be chosen separately for each box, and even for each window, subject only to `N >= M` in every window used. Larger M makes the cells finer: the deficit `D ~ 1/M` falls and the cell quantization gets sharper.
- **Hypothesis check at M = 400, 800.**
  - With `q >= 13,596` the constraint is `len >= (M+2)/q`, that is `len >= 0.02957` (M = 400) or `len >= 0.0590` (M = 800).
  - The constraint is enforced per option in `p1core.py`.
  - It binds only for the c = 0 boxes, and those fall back to M = 200 (2.3).
  - The cell width is `w = len/M` q-units, so a class holds `N/M >= 1` real elements. That is the integer-rounding requirement, and it is exactly `N >= M`.

**Fallback.** If no option of a box is admissible at M, the run retries M/2, M/4 and M/8. This happened only for the 65 c = 0 boxes, all at M/2 = 200, with gaps of at least 10,125 demands.

---------------------------------------------------------------------------

## 3. Every n above a reference point: q-monotonicity of the certified slack (proof)

**Uniform Lemma.** Fix a box, an option (kind, j, orientation) and M. Let `u_ref = 6/n_ref`. Let I be an interval of n >= n_ref on which `e(n) <= e_ref` and `(2^{W(n)}+2)*6/n <= THR_ref`. Suppose the option is admissible at `u_ref` and `G_pv(u_ref) >= g` (computed with e_ref and THR_ref). Then for every n in I the box is certified, with a gap of at least `g*q_ref` demands.

*Proof.* Write `u = 6/n <= u_ref`.

1. **Admissibility is monotone.** Each rule only gets weaker as u decreases:
   - `j >= u` (TU) and `j >= 2u` (UU);
   - `nb = j` iff `j >= 3u`;
   - `len >= (M+2)u`;
   - tight rule 1, "drop if `t >= 2u` and `t >= 1-rh-2u`". For `t > 0`, the box grid gives `t >= 1/240 > 2u`, so only the second clause varies. It gets harder to satisfy, so the option is dropped less often.
   - tight rule 2, "drop if `j >= kl-2u`", likewise.
   - x and y: x qualifies iff `rs(u) - Fm_T(u,x) - rh > THR(u)`. Here `rs(u)` does not decrease as u falls, `Fm_T(u,x) = a_T(u) + S_T(<x)` does not increase, and `THR(u) <= THR_ref`. So `x_ref` still qualifies at u. The same holds for y.
2. **The model quantiles are monotone.** Every cell value has the form `V[min k : S_k >= s(u)]`, with
   - `s(u) = kl - nb + w i - (4+533)u - 6eps` (bridge),
   - `s(u) = 1 - rh - t + w i - (4+799)u - 6eps` (T),
   - `s(u) = kl - 533u - 6eps` (rs).

   Each s(u) is decreasing in u, so the cell values at u are pointwise >= those at u_ref. The u_ref values are therefore valid lower-end quantiles at the true n, by Lemma C and the rank shift at n.
3. **Apply the Cell Lemma at the true n with the u_ref quantiles.** Each real pair of class c has LB >= LB_c(u_ref). So `{real pairs with LB <= v}` is contained in the union of the classes in `S_ref(v) = {c : LB_c(u_ref) <= v}`. This is a FIXED set, independent of n. By the tiling (c), applied to S_ref(v) for any N,
   $$\#\{LB\le v\}\le q\,\mathrm{Mass}^{\rm int}_{\rm ref}(v)+q D+\mathrm{RUNS}_{\rm ref}(v)+\#\{\text{end pairs}\le v\}+C_0 .$$
   The class weights `nb/M` and `t/M` (q-units) and the deficit D do not depend on u. Each end pair weighs one demand, which is `u` in q-units.
4. Dividing by q, the slack at u is at least
   $$\min_v\big[v-\mathrm{Mass}^{\rm fix}_{\rm ref}(v)-(\#\mathrm{end}_{\rm ref}(v)+\mathrm{RUNS}_{\rm ref}(v)+C_0+e+\mathrm{RES})\,u\big]-D-\tau\ \ge\ G_{pv}(u_{\rm ref}),$$
   because every u-coefficient is >= 0, `u <= u_ref` and `e(n) <= e_ref`. The gap in demands is then at least `G_pv(u_ref)*q >= G_pv(u_ref)*q_ref`. ∎

**Consequences.**
- RUNS(n) and W2 are non-monotone step functions, but this does not matter. The predicate "some n' <= n in the same plateau has `G_pv(6/n') >= 0` on all boxes" is up-closed. So ONE exact full-grid run at the start of each (e, W) plateau covers the whole plateau.
- Nothing is sampled in steps of 40, and no numerical monotonicity check is needed.
- The proof uses the per-threshold `RUNS_ref(v)` of a fixed class set. It does NOT claim that the global `max_v RUNS(v)` is monotone, and that claim is false: RUNS(n) does jump.
- The S2 form satisfies the same inequality, because `RUNS_ref(v) <= max RUNS_ref`. So `G_mv(u_ref)` is also a uniform lower bound.

**Side condition (Shift Lemma at tight options).** The extra pair's LB, at least 0.2q, must be >= s+c. Here `c <= (e+RES+C0+RUNS) + q(D+tau)`, which is under `(256+22+400) + 0.0076q < 0.06q` for q >= 13,596, while `0.2q - 2 >= 2,717`. So this holds on every plateau. S2 stated it only for q >= 14k.

**Plateaus.** (`w2tail.py`)
- First n with W2 >= 8, ..., 13: 33,649; 187,891; 1,113,959; 7,159,295; 46,750,697; 320,489,005.
- First n with W >= 5, 6, 7, 8: 85,085; 1,616,615; 37,182,145; 1,078,282,205.

The exponent used in THR is `max(5, W(n))`. Reference points:

| interval of n | e | THR coef | reference run |
|---|---|---|---|
| [81,578, 187,890] | 256 | 34 | n_ref = 81,578 |
| [187,891, 1,113,958] | 512 | 34 | n_ref = 187,891 |
| [1,113,959, 1,616,614] | 1024 | 34 | n_ref = 1,113,959 |
| [1,616,615, 7,159,294] | 1024 | 66 | n_ref = 1,616,615 |
| [7,159,295, ∞) | e* = 2048 | 66 | n_ref = 7,159,295 with e* and THR* |

**The infinite tail.** For n >= N_T = 7,159,295, the lemma is applied with:
- `e_ref := sup_{n>=N_T} e(n)*N_T/n = 2048`. The k = 11, 12, 13 values are 2048, 627.3 and 183.0. For k >= 14, `n_k^2 >= P_k` (the product of the first k primes >= 5), and `2^k/sqrt(P_k)` is nonincreasing because `sqrt(p) >= 2`. That gives a bound of 50.3.
- `THR_ref := sup (2^{W(n)}+2)*N_T/n = 66`.

Then `e(n)*u <= e_ref*u_ref` and `THR(n) <= THR_ref*u_ref` for every n >= N_T, which is all the proof uses. (Step 4 needs `e(n)*u <= e_ref*u_ref`, not `e(n) <= e_ref`.)

---------------------------------------------------------------------------

## 4. Results (all exact)

### 4.1 Least n0(M) on the first plateau (e = 256)

Method: bisection on the critical boxes with all options exact, then a full 12,180-box exact run at the result, then an every-n scan below it.

Gaps are in demands at the worst box, which is always (3/5, 0, 19/20). The certified form is G_pv. S2's form G_mv is shown in brackets.

| M | GAP required | least n (crit set, bisection) | gap at n | gap at n-1 | full 12,180-box exact run at n | every-n scan below |
|---|---|---|---|---|---|---|
| 200 (S2's) | 0 | **82,558** | 2.103 [0.103] | -23.70 [-25.70] | all pass, min 2.103 (`full_82558_M200.txt`) | none (bisection) |
| 400 | 0 | **81,578** | 5.056 [3.056] | -7.694 [-9.694] | all pass, min 5.056 (`full_81578_M400.txt`) | none pass in [81,178, 81,577] |
| 400 | 5 | **81,578** | 5.056 [3.056] | -7.694 | same run | same |
| 400 | 5, in S2 max-RUNS form | 82,123 | [5.0007] | [4.997] | (crit set only) | n/a |
| 800 | 0 | **81,097** | 0.172 [-1.83] | -6.167 | (crit set only) | none pass in [80,997, 81,096] |
| 800 | 5 | **81,479** | 7.886 [5.886] | 1.517 | all pass, min 7.886 (`full_81479_M800.txt`) | none pass with gap >= 5 in [81,379, 81,478] |

Further details:
- The 12,180-box runs include the 19 strip boxes, which are delegated to O3. So 12,161 boxes are checked, in both the explicit-defect and the bulk model.
- At M = 400 and n = 81,578:
  - 12,096 boxes use M = 400 and 65 boxes (c = 0) use M = 200;
  - bulk-model minimum gap: 19.80;
  - second-worst box: (13/20, 0, 19/20), gap 88.6.
- At n = 82,558, M = 400 the minimum gap is 34.35 [32.35]. This matches O1's 32.35 (`full_82558_M400.txt`).
- The critical set (`crit300.json`, `crit1000.json`) is the set of boxes with gap < 300 (resp. < 1000) demands at 82,558, M = 400. Each bisection result was then confirmed by the full-grid run, so the crit restriction cannot hide a failing box at the reported n.

### 4.2 Reference runs at M = 400 (full grid, exact): every n >= 81,578

| n_ref | covers | e | THR coef | min gap (demands), both models | worst box | #boxes gap<5 |
|---|---|---|---|---|---|---|
| 81,578 | [81,578, 187,890] | 256 | 34 | **5.056** | (3/5, 0, 19/20) E, RUNS 8 | 0 |
| 187,891 | [187,891, 1,113,958] | 512 | 34 | 564.52 | (7/10, 0, 19/20) E | 0 |
| 1,113,959 | [1,113,959, 1,616,614] | 1024 | 34 | 5,496.4 | (7/10, 0, 19/20) E | 0 |
| 1,616,615 | [1,616,615, 7,159,294] | 1024 | 66 | 8,451.3 | (7/10, 0, 19/20) E | 0 |
| 7,159,295 (sup run) | [7,159,295, ∞) | e* = 2048 | 66 | 40,010.1 | (7/10, 0, 19/20) E | 0 |

By the Uniform Lemma (Section 3), these five exact runs prove that **every n >= 81,578 passes, with a gap of at least 5.056 demands**. This covers every integer, not a sample. The minimum gap over n >= 81,578 is attained at n = 81,578 itself.

### 4.3 Final composition

| regime | certificate | exact least n | slack at n0 = 81,578 | binding? |
|---|---|---|---|---|
| box regime kappa in [0.05, 2], 12,161 boxes (explicit + bulk), M = 400 | P1 (this note), per-threshold Cell Lemma, e = 2^W2 | **81,578** (81,577: gap -7.69) | 5.056 demands (all n >= n0: >= 5.056) | **yes** |
| same, M = 200 (S2/O1, for comparison) | same code | 82,558 (82,557: -23.70) | n/a | - |
| same, M = 800 | same code | 81,097 (gap >= 0); 81,479 (gap >= 5) | n/a | - |
| strip (19 boxes b = a, c = 19/20) | O3, M_s = 863/3025, e = 256 | 46,440 (46,439 fails by 0.02 demands) | 1,887.6 demands = 0.1388 q (M_s = 863/3025) (`out/strip_o3_at_81578.txt`) | no |
| small kappa 0 < kappa < 0.05 | S1 (T-only list, need (518 + 4^W)/q + 1/200 + 1/20) | **24,089** (24,088 fails: -0.0145 demands; exact bisection `out/s1_least.txt`, refines S1's "<= 24,218") | M_T = 27877/63800 vs need 0.11193: 4,419 demands (`out/s1_at_81578.txt`) | no |
| Z2 (n >= P7 = 37,182,145) | O3 Part B (conditional, unaudited) | needs q >= 5.92e6, i.e. only n >= P7 | - | no |

$$n_0=\max(81{,}578,\ 46{,}440,\ 24{,}089)=81{,}578 .$$

The S1 and box regimes meet at kappa = 0.05: S1 covers k < q/20, and the first box starts at kl = 1/20 (O1). This holds for every n >= 81,578.

---------------------------------------------------------------------------

## 5. Remarks and caveats

- **Robustness.** At M = 400 the worst box is always (3/5, 0, 19/20), explicit model, option j index 3. The gap jumps from -7.69 at n = 81,577 to +5.056 at n = 81,578. This is a quantile step of one cell value, not a thin plateau. With the 5-demand requirement in S2's stricter max-RUNS form, the value is 82,123 (gap 5.0007; 82,122 gives 4.997). That is still below S2's 82,558.
- **Sensitivity.**
  - RUNS+1 costs exactly 1 demand. A 5-demand cushion therefore absorbs up to 5 missed O(1) units in RES, C0 or RUNS.
  - M = 800 gains only about 100 in n0. Going beyond M = 400 has diminishing returns, because the binding term is `e/q = 256/q`.
- **Not done or not claimed.**
  - Modelling inputs are inherited as stated: R1/R2 lemmas, Lemma C, Rankin constants (T2b), O3's Z2 lemma for n >= P7, and RES = 16 (S2's enumeration gives 3).
  - The "least n" claims are least over every n in a scanned window just below (400 values at M = 400, 100 at M = 800, with the critical boxes and all options exact). Below that window, the bisection values fail by large margins.
  - n < n0 (54..81,577) is not addressed here.
