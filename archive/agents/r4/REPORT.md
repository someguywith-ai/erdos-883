# R4 report: closing T3's coverage gap (round 2)

## What was done
1. Cost profile of T3 pipeline (check_n, nk=25..30): ~0.3-0.8 s/n for n<=20,000 uncontended (defect_ok python loops ~50%, lemmaG_ok ~35%, gamma batch/union_sets the rest); ~18 s/n near 355,620. Extending to ALL n up to 355,620 (~3.5e5 n x up to 18 s) is infeasible on this shared box in the time-box; no algorithmic speed-up found beyond constant factors (not implemented: the per-n cost is dominated by interpretive overhead, not arithmetic).
2. Dense exact sweep, every integer n (unchanged T3 pipeline, check_n nk=30 k-grid, all r_grid/m_grid/j_cands, defect included, 3 processes): sweep.py -> sweep_{0,1,2}.jsonl.
   RESULT: every n in [3000, 15502] (12,503 consecutive n) has 0 failures. A further 38 n up to 15573 also clean (workers ran ahead; a few gaps there). Stopped at the time-box; n in [15503, 355620] is NOT newly covered beyond T3's earlier sample. Together with T3: all n<3000 (T3, sampled k-grid), so every n in [14, 15502] now passes the pipeline on its k-grid, apart from n=13 (known pipeline-only failure; brute force covers n<=41).
3. Slack analysis (Lemma G part only), slack_min(n) = min over (k,r,m) on the grid of max_j min_s (LB_(s) - s) (pipeline needs >= 3). slack.py -> slack_small.jsonl (every n 14..503, nk=40), slack_big.jsonl (every 7th n in 500..3000, plus 4000, 6000, 10000, 20000, 50000, 1e5, 2e5, 355617, 355620; nk=25). 854 n total.

| n range | #n | min slack (abs) | min slack/q |
|---|---|---|---|
| 14-100 | 86 | 3 (n=14; exactly the threshold) | 0.25 (n=74) |
| 100-200 | 100 | 8 | 0.375 |
| 200-500 | 300 | 14 | 0.353 |
| 500-1000 | 75 | 34 | 0.389 |
| 1000-3000 | 286 | 76 | 0.452 |
| 4000..355620 | 13 | 326 (n=4000) ... 30,187 (n=355,620) | 0.489 (n=4000), -> ~0.509 at 355,620 |

Argmin is always (k ~ q/2..0.6q, r=0, m=q): slack ~ 0.5 q asymptotically (355,620: q=59,270, slack 30,187 = 0.509 q).
Fragile n (slack_min/q < 0.02): NONE in the sampled set (min ratio over everything is 0.25, at tiny n). Below 0.1q: none. So the minimum slack is a constant fraction of q, far above the O(2^omega) perturbation terms (the pipeline's own tier-1 error is 2^{w(a)+w(b)}, w<=5-6 per number).
Caveat: this measures only the Lemma G sorted-Hall slack on T3's coarse (k,r,m) grid; the defect check is pass/fail (no slack recorded); slack on the non-grid (k,r,m) is not measured.

## Rigor status (no all-n claim)
- Sufficient inequality that WOULD give an interval argument: if for n and every (k,r,m,j) in the FULL parameter range, LB_(s)(n)-s >= 3 + Delta, and passing from n to n' in [n, n+h] changes each coprime-count LB by at most Delta(h) (each count changes by <= h*2^{omega}... plus changes in U, T, D, k-ranges), then n' passes. Observed Delta needed (O(h*2^6)) << 0.25q for q>=~30 so such a condition looks satisfiable, BUT the sets U, T, the orderings by rho, the kmin=U2/4+1 and the whole grid change with n, so this is NOT proved here, and the slack was only measured on the grid. Not claimed.
- Covered now: every n in [3000,15502] on the grid (exact integers); all n<3000 (T3). Not covered: all-k at these n (full_check_n is only run by T3 for n<=200); n in [15503,355620] only T3's 579 sampled n.
- Suggested next: a symbolic proof that slack(n,k,r,m) >= c q - C 2^w over the full range, or continuing sweep.py (cmd: python3 sweep.py 15503 355620 w W 30 out.jsonl) with a cheaper defect_ok; at ~1-3 n/s on 3 cores contended, [15503, 50000] alone needs ~5-8 h.

Files: pipeline.py (copy of T3, unchanged), sweep.py, slack.py, sweep_*.jsonl, slack_small.jsonl, slack_big.jsonl
