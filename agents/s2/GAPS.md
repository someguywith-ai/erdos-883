# S2: closing the five "sketch/guess" items in the n0 derivation (Erdős #883, round 4)

Scripts and outputs are in `agents/s2/`. Base = R6's `cert_atoms.py` (copied as `cert_atoms_base.py`; `cert_s2.py` = base plus the tight-option rule of item 4). The base reproduces R6 exactly: with `e = 4^W` and `RES = 16` it gives 140,317, and the binding box margin is bit-identical (0.0445059890).

## 0. Result

| derivation | n0 |
|---|---|
| R6 (e = 4^W(n), flat cell allowance 0.01, RES = 16) | 140,317 |
| item 5 only (e = 2^W2(n)); full exact run at 84,590, RES 8..32 all give the same n0 | **84,590** |
| items 1 + 5 (exact cell allowance instead of 0.01), RES = 16 | **82,558** |
| same, RES = 3 (my enumerated sum, item 4) | 82,558 (RES = 16 is the largest RES that still passes at 82,558; 17 does not) |

**n0 changes: 140,317 -> 82,558** (certified inequality). Items 2, 3 and 4 do not move it (they only needed proofs or checks). The whole drop comes from item 5. R6's 4^W is valid but loose, and the W(n) jump at n = 85,085 is what forced 140,317. Item 1 adds about 2,000.

Exact checks at n = 82,558, RES = 16, e = 256 (`out_full_exact_82558.txt`, `out_adj_82558.txt`):
- Raw exact margin at the binding box (3/5, 0, 19/20), UU option: 5536459/330232000.
- Exact allowance at that box: j = 3/16, t = 13/16, runs = 8, so allow = (2j+t)/200 + (8+6)/q = 0.0069550.
- Adjusted exact margin: 0.0198104. The need is (256+16)/q + 3.5e-5 = 0.0198029. The gap is 0.103 demands in absolute count.
- All 12,180 boxes pass (float adjusted margin >= need; explicit worst 0.019810, bulk worst 0.021831). Strip worst margin 0.277.
- The scan n = 82,558..84,640 in steps of 40 has no failure; the gap grows smoothly from 0.10 to 60 demands (`out_scan_adj.txt`).
- n = 82,557 fails: the margin plateau is 0.017935 against a need of 0.019803.
- For all larger n: the critical-box exact checks at 85,085, 100,000, 140,317, 187,890/1, 300,000 and 1,113,958/9 all pass (`out_exact_crit_breakpoints.txt`), including the W2 jumps (e = 512, 1024). For n >= 1,616,615 use R6 section 2.4, since 2^W2 <= 4^W.
- The 82,558 plateau is very thin (gap 0.1 demand) and rests on the "runs" count (item 1). A conservative alternative is the flat allowance with RES = 16, which gives 84,590.

## 1. Cell allowance (-2/M)

**The flat 2/M was not proved, and the sketch was incomplete in two ways.**
- R1's count "at most (bw+tw) <= 1.05/M extra pairs" is right for the bulk model only. It ignores the per-class integer rounding, which accumulates over runs of classes.
- In the explicit-defect model the bridge interior has only M-1 cells (the top cell is b_end). That gives a deficit of 2*nb/M, not nb/M.

**Cell Lemma (proved).** Take a window of N >= M real elements y_1 <= ... <= y_N with y_i >= v_{c(i)}, where c(i) = ceil(iM/N) and v_c is the lower-end quantile of cell c (nondecreasing). This holds by Lemma C and the rank shift, because cell c starts at offset (c-1)N/M < i. Take the real heavy-first interleave (H_1, L_1, H_2, ...) with H_i = y_{N+1-i} and L_i = y_i.
- (a) H_i has cell index >= M+1-c(i). Reason: M(i-1)/N < Mi/N <= c(i), so ceil(M - M(i-1)/N) >= M+1-c(i). Likewise H_{i+1} has cell index >= M-c(i).
- (b) So the pair (H_i, L_i) has product >= A_c = v_c * v_{M+1-c}, and the pair (L_i, H_{i+1}) has product >= B_c = v_c * v_{M-c}. At c = M/2 the second bound improves to A_{M/2}.
- (c) The number of i with c(i) = c is n_c = floor(cN/M) - floor((c-1)N/M). These counts tile, so over any maximal run [c1, c2] they sum to less than (c2-c1+1)N/M + 1.
- (d) Each class has model weight N/M, and the model list holds A_c (c <= M/2) and B_c (c < M/2). Hence for every threshold v:
  #real{LB <= v} <= q*Mass(v) + (extra class, weight N/M, value A_{M/2}) + RUNS(v),
  where RUNS(v) is the number of maximal runs of {c : LB_c <= v}, summed over the 4 chains (bridge A, bridge B, T A, T B).
- (e) For the explicit bridge interior of M-1 cells, the real N-1 interior elements map to K = M-1 equal-rank cells. The cell start (c'-1)(N-1)/(M-1) is >= (c'-1)N/M because N >= M, so values are still >= v_{c'}. The per-class excess totals <= N/M. The deficit is therefore 2N/M for the bridge family and N/M for the T family (all M cells are interior there).

**Exact allowance (replaces 0.01).** In q-units,
allow = (2*nb + t)/M + (RUNS + C0)/q, with C0 = 6 for end pairs and boundary roundings.
- The explicit UU t=0 shape has deficit nb/M instead of 2*nb/M.
- The bulk model uses (j+t)/M.
- RUNS is computed per (box, option) from the tagged Hall list (`runs.py`, `adj_margin.py`).

**Numerics.**
- RUNS <= 14 at n = 82k..150k (`out_runs_*.txt`; the binding box has RUNS = 8).
- Theoretical maximum: 2 chains of about 50 runs each in each of 2 families, so RUNS <= 200.
- Test of (a)-(d) on 300 random integer instances (N = 2,000..9,000, real quantile values): max over trials of (real - model - [N/M + runs + 1]) = -4 <= 0 (`test_cells.py`).
- At n = 84,590, 100,000 and 150,000 the exact-allowance margins are >= need for all boxes, and above the flat-0.01 margins at the binding box (0.0236 versus 0.0205). The flat 0.01 would NOT be valid for options with 2j+t close to 2 once RUNS/q is added. It is not needed.

## 2. The 13-point j grid

No proof of "max over j is on the grid" is needed, and none is claimed. The certificate says: for each box there EXISTS a strategy (kind, j, orientation) whose Hall list dominates the real list. Each grid j is such a strategy, so the grid only restricts the strategy space, which is sound (a larger max would only help). The model margin is a jagged function of j.
- Example: moving j by 2/q at the binding box changes the margin from 0.0205 to 0.0186, because the cell start crosses the atom boundary.
- Soundness is unaffected, because the real strategy is free to pick the integer j_act it wants: TU j_act <= jq+1 (the free window holds jq elements plus u*), UU j_act <= jq+2 (plus u*, u'). The model carries those forced extras explicitly.
- Remaining integer-rounding issue: only at tight options (see item 4).

## 3. Box cover, pessimistic corners, edges

**Monotonicities used (each is an elementary rank/count inequality).**
- M1 (kappa). k >= kl*q, so u* has rho >= Q_U(kl) (the k-th smallest unit). The top-j of U occupy ranks k-j+1..k, which are >= kl*q-j+1..kl*q. D = k-1-r <= (kh-rl)*q, and the penalties depend on D only through D <= d*q. The model takes the value side at kl and the penalty side at kh, independently, which is pessimistic.
- M2 (rho_T). r <= rh*q. The s-th largest of T_A is >= the (s+r)-th largest of T, which is >= the (s+rh*q)-th largest. The link penalty -r is also worst at rh. D uses rl.
- M3 (D split). The E-connector LB falls with D_E and the link LB depends on D_E+D_S = D. So the worst case is D_E = min(D, 2q), D_S <= q, which is dE = min(d,2), dS = min(d-dE,1). d <= 2, so dS = 0.
- M4 (mu, m below the corner). The real m <= muh*q. Choose the split (j_act, t_act) with t_act >= 1 (TU: t_act = floor(tq)+1; UU with t>0: t_act = floor(tq)) and j_act <= cap_j, summing to m+1. This is possible for all m >= 2 (m = 1 is Theorem 1). Then:
  - The real bridge list is the sub-window top-(j_act - ...) containing the same top element b_end.
  - The real T-block is the top-t_act of the T window.
  - By L4(b) (remove lowest-rho elements), the real interior pair lists are injection-dominated sub-lists. The end pairs (u*,.), (.,b_end), (x,.), (.,b_end) only improve, since the real ends are the heaviest elements.
  - The link penalty -t only decreases.
  - The pure-bridge t=0 shape is needed ONLY when the model itself has t = 0. For smaller m the split t_act >= 1 exists, which resolves the earlier "m below j uses j' = m" worry (T6/R2).
- M5 (existence thresholds). The x, y values are monotone in rho(u*) >= rs (raised by kl) and in rh (r smaller). THR = (2^W+2)/q covers 2^omega(u*) plus u* itself.

**Cover.** Every real triple (kappa, rho_T, mu) has 0 < kappa <= 2, 0 <= rho_T < min(kappa,1) (r <= k-1) and 0 < mu <= 1. It lies in a closed box [a, a+h] x [b, min(b+h, a+h, 1)] x [c, c+h], with a = h*floor(kappa/h) and c = h*ceil(mu/h) - h. The enumerated loops a < 2, b < min(a+h,1), c < 1 contain all of these. The edge cases are covered: kappa = 2 (a = 1.95), rho_T = 1 (b = 0.95 with rh = 1), mu = 1 (c = 0.95).

**Not covered.**
- a = 0 (kappa < 0.05) is skipped by every script. This is the standing gap #1 and is not touched here.
- 19 "strip" boxes (jhi0 < jlo0; R1 said 20) go to R5's strip theorem. The slack there at 84,590 is Delta0' = 0.2811 - 0.05 - 906/q - e/q = 0.149 against s + tau = 0.011. That is the transfer of R5's theorem to the lower n, not re-proved.

**Numeric checks (float, model level).**
- `test_box.py`: 400 boxes (the 200 lowest-margin plus 200 random) x 8 interior real points.
  - 1,610 same-option point evaluations (box corner parameters replaced by the point's own, same j and kind): 0 violations.
  - 1,590 points with t = mu - j < 0: full re-optimisation at the point always >= the box margin (0 failures).
- 456 boxes have jhi0 = jlo0. Their pessimistic corner is infeasible (rh > kl), yet j is squeezed to the exact corner j = kl, t = 1-rh. That is why the tight rule of item 4 is needed.

## 4. RES (absolute O(1) reserve)

The model already carries these explicitly, so they are NOT in RES:
- the defect pad and edge, as single demands of weight 1/q;
- the forced vertices (u* and tau_def in TU; u* and u' in UU), with rank shift SH = 4/q >= |F|;
- the second pad of UU;
- the existence threshold (2^W+2)/q;
- the CRT and Rankin atoms and tau*q.

**Enumeration of all O(1) terms.**

| term | cost in RES | argument |
|---|---|---|
| link penalty -t: real t_act <= tq+1 (TU), <= tq (UU) | 1 | uniform shift of every link demand by <= 1 |
| tight options: T nearly exhausted gives at most 1 extra bridge; all kl*q units used gives at most 1 extra T vertex | 2 | Shift Lemma s <= 2. The model rule requires the extra pair's floor LB >= 0.2 (3/4-dE-dS for a bridge, 1/2-dE for T), which covers s+c <= 0.2q for q >= 14k. `cert_s2.py` drops any grid option violating it. |
| defect edge, pads, forced u', tau_def | 0 | in the model |
| floor/ceil of q | 0 | all pools and Lemma C are in q = n/6 real |
| n mod 6 | 0 | theta_E in [-1/3, 2/3], etc. sit in the 2^omega term |
| |T| = q or q+1 | 0 | |T| in [q-1/3, q+1/2]; the ascending index is >= q-s-r+2/3 |
| f(n)+1 cardinality | 0 | |D| = k-1 exactly |
| k, r, D, m | 0 | box inequalities hold exactly in reals |
| cells | 0 | handled in item 1 |

**RES_enum = 3.** I kept 16 as a hedge. n0 as a function of RES is a thin step function, not 135 per unit:

| RES | flat allowance (e = 2^W2) | exact allowance |
|---|---|---|
| 0..1 | 83,457 | not run |
| 3 | 83,517 | 82,558 |
| 4 | 83,837 | not run |
| 8..16 | 84,590 | 82,558 |

With the exact allowance, RES = 16 is the largest value that still passes at 82,558. With the flat allowance, 84,590 passes for RES up to 32. With e = 4^W, RES 3 gives 138,566 and RES 16 gives 140,317.

The enumeration is my reading of the model, not a machine check. A missed O(1) term moves n0 only if it pushes RES past 16 at 82,558, or past 32 at 84,590.

## 5. 4^W versus 2^W2

For a demand between a and b (both <= n) the loss is 2^omega(g) with g = rad_{>=5}(ab) (two vertices only). Möbius over d | g gives an error of at most (2/3)*2^w per pool, and at most (5/6)*2^w for the combined pool.

omega(g) <= W2(n) = max (|A|+|B|) over disjoint prime sets >= 5 with prod A <= n and prod B <= n. A shared prime can be dropped from B, since B-minus-A has a smaller product and the same union. Using the smallest primes is optimal.

Bounds: W2 <= min(2W(n), W(n^2)). Checked on 1,500 points with 0 violations (`wtable.py`).
- **R6's 4^W = 2^{2W(n)} is valid but loose.** W(n^2) is also valid; W2 is the tight bound.
- **Exact W2 breakpoints.** First n with W2 >= 8, 9, 10, 11: 33,649; 187,891; 1,113,959; 7,159,295 (binary search; R6 had grid-rounded values).

Table (n, W, 2W, W(n^2), W2, 2^W2, 4^W):

| n | W | 2W | W(n^2) | W2 | 2^W2 | 4^W |
|---|---|---|---|---|---|---|
| 84,590 | 4 | 8 | 8 | 8 | 256 | 256 |
| 85,085 | 5 | 10 | 8 | 8 | 256 | 1024 |
| 140,317 | 5 | 10 | 8 | 8 | 256 | 1024 |
| 187,890 | 5 | 10 | 9 | 8 | 256 | 1024 |
| 187,891 | 5 | 10 | 9 | 9 | 512 | 1024 |
| 1,113,959 | 5 | 10 | 10 | 10 | 1024 | 1024 |

At 85,085 the 4^W formula jumps to 1024 while W2 stays at 8. With e = 4^W the n0 below 85,085 is blocked, and 140,317 follows. With e = 2^W2 the e/q term grows only at 187,891 (e = 512, margin 0.063, fine).

The per-demand non-accumulation (R6 section 3.3) is unchanged. For THR, u* needs 2^omega(u*) with omega(u*) <= W(n) <= 5 below 1,616,615; the code uses Wexp = 5.

## 6. Residual gaps (unchanged by this round)
1. kappa < 0.05 hand regime, skipped by all scripts.
2. R5 strip theorem transferred to n = 82,558 without re-proof (slack 0.15q).
3. The Z2 companion lemma for n >= 3.7e7.
4. The RES enumeration is a reading of the model; the 82,558 plateau has gap 0.1 demands (use 84,590 if unwilling to trust the runs argument).
5. n in [55, 82,557] has only grid-sample evidence.

## Reproduce
- Full float screen at n: `OUT=... NP=3 python3 cert_s2.py float N 533 799 6.1e-6`.
- Exact stage: same arguments with `exact`.
- Exact-allowance check: `python3 adj_margin.py N screen.json need`.
- Crossover search: `python3 n0_adj.py RES lo hi crit.json` (exact allowance) or `EMODE=W2 python3 n0_s2.py ...` (flat allowance).
