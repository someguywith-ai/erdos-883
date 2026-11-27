# U2 audit of O3 Part B (Theorem Z2, n >= P7 = 37,182,145)
(Transcribed by the lead from U2's hand-back; U2's own write was refused.)

Verdict: no false mathematical step; every inequality held in U2's own interval arithmetic (z2_iv.py, z2_asym.py, z2count.py + out_*.txt).

Checks (all CONFIRMED unless noted):
1. B(1/2,70) <= 1.455455e-6, f(1/2) <= 1.451279e-6 (own iv, primes<=2e6 + analytic tail).
2-3. delta_D definition; x<=D; X subset Z2; D=0 gives no discards and delta_D>0; if delta_D<1/2 then D <= 12 q B(s,70) for every kept s (continuity of B).
4. Rankin floor delta_0: count of vertices with rho<=delta_0 <= n beta (2 delta_0)^70 = 1/2; exact min rho (0.4908, 0.4586) above delta_0.
5. each vertex is a socket of <=2 demands; defect edge direct; T-links candidates.
6-7. tail list Theta good (Prop 2.4) under (T*): rigorous cover of [delta_0,1/2] with 2000 subintervals; min 1.99847 (P7) .. 1.99979 (1e18); (T*) ratio 1323 / 1420 / 1730 / 8098 / 8.3e5 / 4.4e9 at P7 / 4e7 / 1e8 / 1e9 / 1e12 / 1e18. (O3's 4001-point grid was not a cover; U2's is.)
8. (T*) for all n>=P7 by plateau induction in W (w=7..40; LHS grows >=26x per plateau, RHS <=4x): min ratio 165 at w=7.
9. u* never rho<1/2 when kappa>=0.05: F_U(1/2) = 0.0393 (81,578), 1.88e-4 (P7).
10. Step 9 (tau_def/u' exist after discards): TRUE, margin 104.8 at P7 (O3 said 15,075 using S2's surplus 34/q0; P1's last plateau gives only 66*6/7,159,295 = 5.53e-5 q-units) -> F1.
11. Lemma S7: minimum at rho*=delta_0, 2.9e6 at P7 ("24 beta <= 3.5e-5" off by 4e-8, harmless).
12-13. grid separation Lemma B.5, tight-option rule BR, extra vertices: hold for EXPLICIT-model options only -> F2.
14. requirement Delta_b >= 2c(1/2)+1: slack 0.046 (P7), 0.125 (4e7), 27.1 (1e9) from tau alone; P1's certified gap adds >= 40,010 demands.
15-16. rho<1/2 vertices sit in the atom at 1/2; can appear in T-block or bridges; their demands go to Theta.
17-18. S1' and strip inequalities at n>=P7: slack 2.26e6 and 1.39e6 (arithmetic only).
19. exact counts units/T with rho<1/2: 0/0 below P7; 1/0 to 4e7; 4/0 at 1e8; 28/14 at 1e9; 5,073/2,555 at 1e11 (Rankin bound 40-110x generous).

Answers: kept rho<1/2 vertices get no bulk Hall position; their <=2 demands each form list Theta, shown good separately and merged (Lemma 1.4); number <= 24 eps2 q (truly <=2 for n<1e8); each LB >= 2 q delta_0^2 - e - D >= 0.42q up to 1e11. D=0 is the easiest case. Adversary at n=1e11 (U = k lowest-rho, D=0): Theta <= 15,256 demands each LB ~7e9 vs room 583,333.

Flaws: F1 (moderate, out of date) Step 9/z2_check.py and manuscript Sec 13.3 should be restated against P1's threshold (margin 104.8 at P7, ratio 1.81 growing; still holds). F2 (moderate, scope) BR and Lemma B.5 exist only in build_explicit; build_bulk has no such rule; since the explicit list contains every demand, the bulk check is logically REDUNDANT and the manuscript must say so (n0 is binding on the explicit model anyway). F3-F5 minor: O3 grid not a rigorous cover (analytic argument is); "+1" requirement rests on tau alone; rounding slips.
Inherited, not audited here: box certificate, Uniform Lemma, Cell Lemma, Domination/Shift, S1 margin 26/55, strip derivation.
