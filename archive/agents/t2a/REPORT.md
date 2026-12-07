# T2a: exact rational bulk + defect certification (P0=31, eta=1/10, eps=464/10^8, M=200 cells, h=1/20)

Script: agents/t2a/exact_cert.py (Fraction/int only; no float, no numpy; 4 procs, ~30 s). Outputs: out_left.txt, out_right.txt.

## Results (identical in both tie modes)
- (a) Bulk: 12,200 boxes = 12,180 feasible + 20 strip. Failing = 0. Exact worst margin = **3557/57000 = 0.0624035...** (>= 0.0624, true) at box (kappa_lo,rho_T_lo,mu_lo) = (11/20, 0, 19/20) -- same box as float.
- (b) Strip pointwise (k=q/200, q=1..200; rho_T=kappa, mu=1, D=0, j=k): exact worst = **10137/28600 = 0.354440...**; the minimum is a plateau (k=11/50, 47/200, 6/25 all equal), float reported kappa=0.235, same value.
- (c) Defect: 609 boxes, 0 failing. Exact min-LB = **1/7 = 0.142857...** at (kappa,rho_T)=(3/5,3/5), UU option, y=1/2. NOTE: the claim ">= 0.1429q" is FALSE as stated (1/7 < 0.1429); the float printout "0.1429" is rounding. Correct statement: min-LB >= 1/7 q > 0.1428 q > 0. Verdict (positivity) unchanged.
- Float baselines agree to 4 digits (0.0624, 0.3544, 0.1429->1/7 rounded); no box flipped sign.

## Ties
Tie choice in Q (numpy side='right' = optimistic vs 'left' = pessimistic) and in r2 changes nothing: results identical in out_left/out_right. Certified numbers use 'left' (pessimistic). rs uses left limit (float used kl-1e-9).

## Modelling points checked / flagged (exactness does not change any verdict)
1. -2/M allowance is an ad hoc subtraction (2/200 = 0.01), not derived from the cell discretisation; Q at the left endpoint of each cell is pessimistic for the cell values (monotone Q), but the position shift of the interleaved sorted order and mass rounding are only covered by this heuristic term. Needs a hand proof (margin 0.0624 vs 0.01 allowance leaves room).
2. j grid (13 points between jlo and jhi): taking max over a subset of j is sound as a sufficient strategy choice (more j only raises the max); it is NOT a statement over all real j, but none is needed. (Finer grid not rerun: the exact lattice assumes 13 points.) Whether one j serves the whole box relies on the monotonicity argument (pessimistic kl, rho_T_hi, mu_hi) which is outside this check.
3. Float 1e-12/1e-9 tolerances replaced by exact comparisons (t > 1-rh -> infeasible; jhi<jlo -> strip; defect conditions >0). Counts match (12,200 / 20 strip).
4. Defect: u* uses rs = Q_U(kappa_lo), the HEAVIEST unit of U (the k-th lowest), described as "lightest vertex of U ... pessimistically". If the defect vertex can be any unit of U (including lightest, rho=1/2 tail), the check is not pessimistic; needs justification (T1/T4). Also r2 uses Q(kl-1/100), a 0.01 hardcoded offset. Defect cells M=50 arg in float code is unused.
5. Defect k<=1/20 boxes skipped (Theorem 1 regime) as in original; U-U T-segment pads still unchecked (T1).
6. Tail 6*eps: eps used as exact 464/10^8; its validity is T2b's job.
