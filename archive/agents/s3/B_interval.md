## Option B: interval-in-n transfer (PARTIAL: proved pieces, plus exactly what is missing)

Setting. Fix a configuration P = (k, r, m, j) of the pipeline. At each n the pipeline builds a list of demand lower bounds
(bridge pairs: LB = max(gamma_ev(a,b;n) - D, 0) + max(gamma_T(a,b;n) - r - t, 0), with D = k-1-r, t = m+1-j;
T-block pairs: LB = max(gamma_E(a,b;n) - DE, 0), DE = min(D, nE(n))) and Lemma G needs sorted LB_(s) >= s + 3.
Write n' = n + Delta.

B1 (monotone counts; proved, trivial). For FIXED integers a, b the counts gamma_ev, gamma_E, gamma_T of evens / (2,4 mod 6) / (3 mod 6) integers in
[1,n] coprime to ab are non-decreasing in n; passing n -> n+Delta they grow by at most ceil(Delta/2), ceil(Delta/3)+1, ceil(Delta/6)
(the number of new elements of each class in (n, n+Delta]). The tier-1 bound floor(max(n rho_a rho_b/2 - 2^w - D,0)+...) is also non-decreasing in n.
Hence for an UNCHANGED pair and unchanged (k,r,m,j) the LB is non-decreasing in n; the only term that can decrease is DE = min(D, nE(n)),
and only when D > nE(n) (i.e. k within 1 of the number of units N, since |N - nE| <= 1); it then drops by at most ceil(Delta/3)+1.

B2 (swap lemma; proved). Let L be a list with L_(s) >= s + 3 + a for all s (i.e. Lemma-G slack >= a). Let L' arise from L by deleting
any a entries and inserting a entries each of value >= a + 3. Then L'_(s) >= s + 3 for all s.
Proof: let M = L minus the deleted entries; M_(s) >= L_(s) >= s+3+a, so #{M <= x} <= max(0, x-3-a). New entries add at most a to the count #{<= x}, and
none counts for x < a+3, where #{M <= x} = 0 as well. So #{L' <= x} <= max(0, x-3), which is the Hall condition. QED.

B3 (what changes with n). Between n and n', (i) U_k(n') (the k lowest-rho units) differs from U_k(n) by at most a_U = ceil(Delta/3)+1 elements; (ii) the
T-order and the deleted block of r heaviest T change by at most a_T = ceil(Delta/6)+1 elements; (iii) kmin = floor(U2(n)/4)+1 and the k-grid move; (iv) the defect check
(which only needs 2-3 explicit partner vertices) is re-run. If one is free to CHOOSE the n' bridge path (the proof needs only that SOME valid strategy exists,
not that it is the pipeline's rho-interleave), each entering or leaving vertex only changes the <= 2 path pairs incident to it, so at most a = 2(a_U + a_T) pairs
differ from those of n, and B1 says all the other pairs keep (or raise) their LB.
Consequence (conditional). If at n the FULL-parameter slack satisfies  min over (k,r,m,j) of min_s (LB_(s) - s - 3) >= a(Delta) + (DE correction) = 2(ceil(Delta/3)+ceil(Delta/6)+2) + ceil(Delta/3)+1,
and every NEW pair at n' has LB >= a(Delta) + 3, then n' passes.
With Delta = 1000 this needs slack >= 1200 or so (~ 0.07 q at q = 16,000; measured slack ~ 0.50 q), i.e. a stride of about 0.05 q-0.1 q is affordable
in the sense of B2 alone.

What is NOT proved (hence Option B does NOT certify the interval):
 (a) The hypothesis is about ALL (k,r,m,j); the pipeline (and my C port) only tests k on a ~55-point grid (+ dense-k samples), r on 7 values, m on 7 values, j on 5 candidates.
 (b) The new-pair condition 'LB >= a+3' for entrants is a per-element statement: LB of a pair with small rho (rho_min ~ 0.54 for units <= 355k) is
     n rho^2/2 - 2^10 - D (+ T-term), which for D close to N = n/3 is NEGATIVE unless rho^2 > 2/3. So entrants of low rho must be shown never to land
     in a bridge/T-block window for large k, a structural property of 'top-j of the k lowest rho' that I did not prove.
 (c) The bridge path of n' obtained by splicing is not the pipeline's, so the interval lemma certifies existence of a strategy, not the pipeline's pass/fail.
So B1-B2 are proved ingredients; the interval theorem needs (a) full-parameter slack (a monotonicity-in-k/r/m argument, which the R-series 'bulk' proofs supply asymptotically)
and (b). Empirical support: slack_min(n) is extremely smooth, |slack(n+1)-slack(n)| <= 6 over every evaluated adjacent pair, slack/q in [0.49, 0.513].
