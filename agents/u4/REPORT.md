# U4 report: independent re-derivation of Rankin bound, tail bound, CRT atoms
(Transcribed by the lead from U4's hand-back; U4's own write was refused.)

Verdict: all three inputs hold; no false step found.

(a) Theorem R CONFIRMED. Steps: 1[rho<=delta] <= (delta/rho)^alpha; rho(u)^-alpha = prod_{p|u}(1+g(p)) = sum_{d | rad_{>=5}(u)} g(d), g(p)=(1-1/p)^-alpha - 1 >= 0; swap sums (nonnegative terms); #{u<=x in population : d|u} <= floor(x/d) <= x/d (any subset of [1,x]); sum g(d)/d = Pi(alpha). Only the x/d bound is valid (x/(3d) fails pointwise, e.g. x=d=5). Bound is per n, used that way in manuscript (atom 6 eps q per population). f(delta)<=delta/10 on (0,1/2]: B(delta,70)/delta = delta^69 Pi(70) <= 2^-69 Pi(70) <= 2.911e-6.

(b) Tail CONFIRMED. Same proof over primes >31; valid for units and T since both are subsets of [1,n]; cert <= rho off Z1 u Z2 because rho = rho_31 * h. Side fact: Z1 empty for n < 37*41*43*47*53 ~ 1.6e8.

(c) CRT / Lemma C CONFIRMED. Mobius inversion on 2^P: count = sum_T c_T N_T for any family (up-closed not needed). P_T = +-1 mod 6 so N_T = units(floor(n/P_T)) (units), floor((floor(n/P_T)+3)/6) (T). theta_U in (-2/3,2/3], theta_T in (-1/2,1/2] => T constant 799/2, so 799 conservative. Main term sum c_T/P_T = sum_{S in F} d(S) exactly. Whole periods: theta_T=0 when 6*prod P | n. For y>=1/2, cert<=y iff rho_31<=y/0.9: clipping creates no new families; max over all 513 threshold families = 799 (still 799 restricted to t>=5/9). Lemma C (left inverse of CDF) matches p1core.Q.

Numbers (own method: integer fixed-point with directed rounding; own tail sum_{p>X} p^-2 <= 2/X^2 + 1/(3X), X=1e6):
| f(1/2) (alpha=68.59) | 1.4512587e-6 |
| B(1/2,70) | 1.4554342e-6 |
| sup_{delta<=1/2} B(delta,70)/delta | 2.9108685e-6 |
| eps_tail(31,0.10) (alpha=190.15) | 4.6320881e-6 |
| eps_tail(43,0.08) | 1.4948729e-6 |
| eps_t + eps_2 | 6.0834e-6 (<= eps_tot = 6.1e-6) |
| 24 eps_2 | 3.483e-5 (<= tau = 3.5e-5) |
C=799 recomputed by incremental Mobius in exact rationals (different algorithm). Real integers, every n<=2e6, all 513 families: max |count - model| = 42.0 units (bound 532.7), 33.0 T. Identity count - model = sum c_T theta_T held at 50 sample n.

(3) Atom vs deletions CONFIRMED independent: in agents/p1/p1core.py the atom only changes quantile values Q(position); deletions dE, dS, rh subtracted after the product (rh also shifts T window); nothing in the margin scales with D.

Caveats: eps_tail slack 0.004% vs stated 4.6323e-6. Dropping Z2 vertices (rho<1/2, n>=3.7e7) relies on Theorem Z2 (under audit by U2).
Files: rankin_fx.py, crt_u4.py, crt_empirical.py, rankin_sanity.py, out_*.txt
