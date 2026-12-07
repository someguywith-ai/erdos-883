# T2b report: interval-arithmetic Rankin / tail certification
Code: rankin.py (library), run.py (driver); output: run_output.txt. Run: `python3 run.py 2000000` (~3.5 min).

## Method / assumptions
Pi_{>=pmin}(a) enclosed with mpmath.iv (80 bits): primes pmin<=p<=X=2e6 exactly in intervals (sieve is integer);
p>X: log(1+y)<=y; g_a(p)=(1-t)^-a-1 <= a t (1-t)^(-a-1) (mean value thm, t=1/p), so g_a(p)/p <= a p^-2 (1-1/X)^-(a+1);
sum_{p>X} p^-2 <= sum_{n>X} n^-2 < 1/X (elementary; no RS/Dusart needed). alpha is picked by float search;
any alpha is valid, so only the interval evaluation at the chosen alpha matters.
Tail derivation (checked): event prod_{p>P0,p|x}(1-1/p)<1-eta =: h(x)<1-eta. Indicator <= ((1-eta)/h)^a = (1-eta)^a h^-a,
h^-a = sum_{d|x, d sqfree, primes>P0} g_a(d). Count <= n (1-eta)^a Pi_{>P0}(a), using #{x<=n: d|x}<=n/d (integers),
#{units<=n: d|·}<=n/d (true bound n/(3d)+2/3, <=n/d when n/d>=1, else 0), same for T (floor((floor(n/d)+3)/6)<=n/d). Direction correct:
(1-eta)^a with the product Pi_{>P0}. NB the bound is relative to n (not to #units), as the dossier uses ("*n").

## Results (certified upper bounds, upper interval endpoint)
| item | alpha | bound | dossier | stands? |
|---|---|---|---|---|
| eps_tail(31,0.10) | 190.15 | 4.632266e-6 | 4.64e-6 | YES, but only barely (0.17% slack); alpha=171/209 give 5.4e-6 > 4.64e-6, so alpha matters |
| eps_tail(43,0.08) | 253.87 | 1.494950e-6 | 1.5e-6 | YES (0.3% slack) |
| f(1/2)=delta^a Pi(a) | 68.59 | 1.451279e-6 | 1.46e-6 | YES |
Rankin table rows reproduced (delta,alpha,bound): .8,7,0.617; .7,14,0.150; .6,29,6.18e-3; .55,45,2.75e-4; .5,70,1.455e-6; .4,228,2.05e-19; 1/3,684,4.94e-52. All match the dossier.
Rational certificates: e.g. 4.64e-6 = 29/6250000 ... (compare float endpoints above; endpoints are rigorous upper bounds, so 4.64e-6, 1.5e-6, 1.46e-6 are certified as stated).

## f(delta) <= delta/10 on (0,1/2]  (item 2)
Grid not needed. f is only used through the bound B(delta,a)=delta^a Pi(a), valid for every a>0. For fixed a>=1,
B(delta,a)/delta = delta^(a-1) Pi(a) is nondecreasing in delta, so sup over delta<=1/2 is at delta=1/2.
Certified at a=70: sup_{delta in (0,1/2]} B/delta <= 2.910910e-6 <= 0.1 (iv). So f(delta)<=delta/10 holds for ALL delta in (0,1/2]
(margin ~3e4), with the single alpha=70 (and 40, 100 also work: 1.2e-5, 9.8e-6). No grid, no monotonicity-in-delta covering needed.
Dossier's argument as written (f(delta)<=f(1/3), then "below 5e-51 the corollary applies") is a correct *cover* only down to
delta ~ 10 f(1/3) ~ 4.9e-51 and then leans on the asymptotic corollary with an o(1) (not explicit); the naive monotonicity step fails for
delta < 10 f(1/3) as the caller suspected. The fixed-alpha argument above repairs this fully and explicitly; the honest statement needed is
f(delta)/delta <= 0.1, i.e. delta^(a-1) Pi(a) <= 0.1, which a fixed alpha>1 gives for all small delta. (f here = inf_a B, so f<=B(.,70).)

## Verdict
No dossier number fails: 4.64e-6 and 1.5e-6 stand (certified 4.6323e-6, 1.4950e-6), 1.46e-6 stands (1.4513e-6). Caution: slacks are <0.5%,
so any downstream use must use the stated rounded values (not smaller ones) and the specific alpha. Caveat: bounds are in units of n (not #units).
