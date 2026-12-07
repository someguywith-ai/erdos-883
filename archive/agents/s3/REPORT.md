# S3 report: exhaustive finite-n sweep of the T3 pipeline on [15503, 140316] (Erdős #883)

## Result (one paragraph)
A C port of agents/t3/pipeline.py `check_n` (tlink=True, EXTRA=3, k-grid nk=30 -> 54-58 points per n) was validated bit-for-bit against T3's Python, then run on
EVERY integer n in [15503, 140316] (124,814 values, none skipped, none sampled). **0 failures.** Together with R4 (every n in [3000,15502], 0 failures) and T3 (n<3000),
the pipeline passes on its grid at every n in [14, 140316] (the C port also re-ran [14,15502]: 0 failures, identical k-grid sizes and pass/fail to R4's 12,503 sweep records for n>=3000).
Margin: slack_min >= 1308 absolute everywhere (threshold is 3); slack_min/q lies in [0.4915, 0.5125] over the whole range. NO fragile n (minimum ratio 0.4915 at n~135.7k-136.0k).

## Coverage statement (what is and is not verified)
EXHAUSTIVE in n: every n in [15503,140316] (file out/all_results.txt, 124,814 lines, gap-free, checked by analyze.py).
SAMPLED / GRID in the other parameters (exactly as in T3/R4, NOT exhaustive):
 * k: ~54-58-point grid per n (the standard T3 k_grid with nk=30). Dense-k evidence (out/densek.txt): ALL k in [kmin,N] (5k-10k values) for n=15503,15999,17001,20000,22222,25000,27777,30000
   and every ~N/3000-th k (2.5k-3k values) for n=35000,45000,60001,75000,90000,105000,120000,140316: 0 failures; dense-k slack_min is within 0.2% of grid slack_min (e.g. n=140316: 11496 vs 11516).
 * r in {0,1,top,top/2,top/4,3top/4,top-1}, m in {q,3q/4,q/2,q/4,1,2,3}, j in 5 candidates: unchanged from T3. Dense (r,m) check (29 r-values x ~45 m-values, out/denserm.txt) at
   n=3000,8000,15503,20001,30000,45000,60001,80000,100000,120001,140316 (grid k): 0 failures; plus dense-k (stride ~N/200) x dense (r,m) at n=20000,60001: 0 failures.
 * The slack argmin is always (k~q/2..0.6q, r=0, m=q) for all 124,814 n (r=0 and m=q in 100% of cases; except small n<~3000 where other r occur).
 * All the usual caveats of the pipeline remain: it is a sufficient-condition check of the Lemma-G/defect scheme (rho-ordered adversary + Domination lemma etc.), not a brute-force search; the defect check is pass/fail.
 So "every n passes the pipeline on its (k,r,m,j) grid" is exhaustive in n; "pipeline passes for all k,r,m" is supported by dense samples but not proved.

## Code and validation
* agents/s3/pipe_k.c (final; gcc -O3 -march=native -ffp-contract=off -lm). pipe.c = earlier slower version used for n<=~32.5k of the sweep (both give identical lines; 490 overlapping n compared: 0 differences).
  Usage: `./pipe_k lo hi stride offset nk wm_every outfile NMAX kstride dense`. Per-n output line: `n q nks nfail slack_pipe argmin(k,r,m) first_fails [WM wmslack argmin]`.
  slack_pipe = min over grid configs of (min_s LB_(s) - s) at the j actually accepted (pass iff >= 3). WM = T3's `worst_margin` semantics (max over all j candidates, no defect), computed every 50th n (2,506 values).
* Faithfulness: same sieve/rho (float product in ascending prime order), same stable (rho,value) ordering, same interleave, same tier-1 floating-point formulas (no FMA contraction), same exact inclusion-exclusion
  gamma (evens / 2,4 mod 6 / 3 mod 6), same defect_ok (TU then UU, 60/40/40/80 limits), same U2, kmin, k_grid (numpy geomspace replicated), r/m/j grids.
  Speed-ups that do not change results: histogram Hall check (sorted LB_(s)>=s+3 <=> for every v with c(v)=#{LB<=v}: v-c(v)>=3), per-n gamma cache, per-k coprime-list cache in defect_ok, block-vectorised tier-1 loop, cached bridge arrays per (k,j).
* Validation (out of date: val/): 117 n (14,15,20,33,47,61,74,99,150,311,500,777,1234,2500,3001,5000,8191,12000,15502,15503,16000,20011,25000,33333,40000,50021,60000,75000,90001,100003,120000,140316 plus 85 random n in
  [14,500],[500,5000],[5000,15503],[15503,40000],[40000,80000],[80000,140316],[140317,355000] ) : every output field (n,q,nks,nfail,slack_pipe,argmin config,fail list, and WM slack+argmin where computed) IDENTICAL to ref.py
  (a transcription of check_n/worst_margin around T3's unmodified pipeline.py). Validation was repeated after each optimisation (pipe.c and pipe_k.c). Files val/p.txt, p2.txt (Python) vs c*.txt (C).
  Also [14,15502] and 12,503 R4 records: nk and nfail agree for all.
* Cost: ~0.01 s/n at n=15k, ~0.1 s/n at 140k (C), versus 3-18 s/n in Python.

## Outputs
out/all_results.txt (per-n lines, sorted), out/analysis.txt (summary below), out/densek.txt, out/denserm.txt, out/denserm_k.txt, out/low.txt ([14,15502] re-run), out/ph_*.txt, out/full_*.txt (raw), val/*.
Summary (analyze.py): n evaluated 124,814; missing 0; failures 0; nks 54-58; lowest slack/q (0.4915): n=135942,135954,135966,135978,135990,136002,136026,136050,135756,... slack abs 11121-11145 (q~22.6k);
by range min slack/q: [15503,20000) 0.5045 (n=15876); [20000,30000) 0.5048; [30000,50000) 0.4968 (n=42588); [50000,80000) 0.4971; [80000,110000) 0.4980; [110000,140317) 0.4915. min absolute slack 1308 (n~15.5k).
Smoothness: |slack(n+1)-slack(n)| <= 6 for all adjacent pairs, |d(slack/q)| <= 0.00117 per step.

## Option B (interval lemma): partial only, see B_interval.md
Proved ingredients: (B1) coprime counts for fixed elements are nondecreasing in n with increments <= ceil(Delta/2),ceil(Delta/3)+1,ceil(Delta/6) (only DE=min(D,nE) can lower an LB, by <= ceil(Delta/3)+1, and only for k within 1 of N);
(B2) swap lemma: Hall slack >= a plus replacing a entries by entries >= a+3 preserves Lemma G. With slack ~0.5 q a stride Delta ~ 0.05-0.1 q is affordable for B2.
NOT proved: (a) the lemma needs the slack over ALL (k,r,m,j), not the grid; (b) entrants' own LB >= a+3 (false for low-rho pairs when D~N=n/3; needs the structural 'top-j of k lowest rho' argument); (c) it certifies an existence of a strategy, not the pipeline's pass.
Since the exhaustive sweep covers every n directly, Option B is not needed for the n-coverage; it would only matter to remove the k/r/m grids.

## Flags
No failure anywhere. Note the n<=3000 low range has smaller relative slack (min slack/q 0.18 at n=102 with nk=30; abs 3 at n=14), still passes. Everything here is evidence for the pipeline's sufficient condition, not an independent proof; it relies on the same modelling assumptions as T3 (Domination, Shift, T-link legitimacy).
