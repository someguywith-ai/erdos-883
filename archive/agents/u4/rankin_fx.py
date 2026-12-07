"""U4: independent rigorous upper bounds for Rankin products, by fixed-point INTEGER arithmetic with directed rounding
(no mpmath, no floats in the certified path).  A value v is represented by an int V with v = V / 2^B.
Every quantity carried as an upper bound is rounded up (ceil), every lower bound down (floor).

Pi_{>=pmin}(alpha) = prod_{p>=pmin} (1 + g(p)/p),  g(p) = (p/(p-1))^alpha - 1, alpha = a/b rational.
 primes pmin <= p <= X: factor bounded above via  L_up >= log(p/(p-1))  (atanh series + remainder),
   z_up = ceil(a L_up / b), E_up >= exp(z_up) (argument halving + Taylor + remainder, squarings rounded up).
 primes p > X (own derivation, no Rosser-Schoenfeld):  z = alpha*log(p/(p-1)) <= alpha/(p-1);  e^z-1 <= z/(1-z)
   so g(p)/p <= alpha/(p(p-1-alpha)) <= alpha/(p^2 (1-(1+alpha)/X));  sum_{p>X} p^-2 <= sum_{m>X, (m,6)=1} m^-2
   <= 2/X^2 + 1/(3X)  (two integers coprime to 6 in each block of 6, each > X+6j; integral comparison);
   log prod <= sum g/p =: tau,  prod <= 1/(1-tau).   All exact Fractions.
Integer alpha: second independent route (exact big-int power p^a/(p-1)^a, ceil).
"""
import sys
from fractions import Fraction as Fr

B = 192
ONE = 1 << B

def cdiv(a, b):  # ceil(a/b), b>0
    return -((-a) // b)

def primes_upto(N):
    s = bytearray([1]) * (N + 1); s[0] = s[1] = 0
    for i in range(2, int(N ** .5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
    return [i for i in range(N + 1) if s[i]]

def log_ratio(num, den, up=True):
    """bound for log(num/den), num>den>0: 2*atanh(s), s=(num-den)/(num+den); series sum_{k odd} s^k/k.
    up: partial sum (ceil) + remainder <= s^(K+2)/((K+2)(1-s^2)) * 2 ; down: partial sum (floor)."""
    sn, sd = num - den, num + den
    tot = 0; k = 1; pn, pd = sn, sd  # s^k = pn/pd
    while True:
        term = (2 * pn * ONE) // (k * pd) if not up else cdiv(2 * pn * ONE, k * pd)
        tot += term
        if term <= 1 and k > 3: break
        k += 2; pn *= sn * sn; pd *= sd * sd
    if up:
        # remainder after last k: sum_{j>=k+2 odd} 2 s^j/j <= 2 s^(k+2)/((k+2)(1-s^2))
        rn = 2 * pn * sn * sn * sd * sd; rd = (k + 2) * pd * sd * sd * (sd * sd - sn * sn)
        tot += cdiv(rn * ONE, rd)
    return tot

def exp_fx(Z, up=True):
    """bound for exp(Z/ONE), Z>=0 int."""
    m = 0
    while Z > (ONE >> 4):  # reduce to w <= 1/16
        Z = cdiv(Z, 2) if up else Z // 2; m += 1
    # Taylor
    tot = ONE; term = ONE; k = 1
    while True:
        term = cdiv(term * Z, k * ONE) if up else (term * Z) // (k * ONE)
        tot += term
        if term == 0 or (term <= 1 and k > 2): break
        k += 1
    if up:  # remainder <= term_{k+1}/(1-w) <= 2*term_{k+1}, term_{k+1} <= term*w/(k+1) <= term
        tot += 2 * (term + 1)
    for _ in range(m):
        tot = cdiv(tot * tot, ONE) if up else (tot * tot) // ONE
    return tot

def Pi_up(a, b, pmin, PR, X):
    """returns (upper bound int for prod_{pmin<=p<=X}, exact Fraction upper bound for prod_{p>X})"""
    P = ONE
    for p in PR:
        if p < pmin: continue
        if p > X: break
        L = log_ratio(p, p - 1, up=True)
        Z = cdiv(a * L, b)
        E = exp_fx(Z, up=True)
        y = cdiv(E - ONE, p)
        P = cdiv(P * (ONE + y), ONE)
    al = Fr(a, b)
    assert al < X / 2
    tau = al / (1 - (1 + al) / X) * (Fr(2, X * X) + Fr(1, 3 * X))
    tail = 1 / (1 - tau)
    return P, tail

def Pi_up_int(a, pmin, PR, X):
    """integer alpha: exact power route."""
    P = ONE
    for p in PR:
        if p < pmin: continue
        if p > X: break
        E = cdiv(p ** a * ONE, (p - 1) ** a)
        y = cdiv(E - ONE, p)
        P = cdiv(P * (ONE + y), ONE)
    return P

def pow_up(num, den, a, b):
    """upper bound for (den/num)^(a/b) with num>den, i.e. exp(-(a/b) log(num/den)) <= 1/exp_low(...)"""
    L = log_ratio(num, den, up=False)
    Z = (a * L) // b
    E = exp_fx(Z, up=False)
    return cdiv(ONE * ONE, E)

def to_float(V): return V / ONE

if __name__ == "__main__":
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    PR = primes_upto(X)
    out = []
    def rep(name, val_fx_up, tailfr, extra=None):
        # final certified bound = val_fx_up/ONE * tail (round up via Fraction)
        bound = Fr(val_fx_up, ONE) * tailfr
        out.append((name, float(bound)))
        print(f"{name:45s} <= {float(bound):.7e}   (as Fraction-upper, tail factor {float(tailfr):.10f})", flush=True)
        return bound
    res = {}
    # (a) Theorem R constants: Pi over p>=5
    for (a, b) in [(70, 1), (6859, 100), (69, 1), (68, 1)]:
        P, tail = Pi_up(a, b, 5, PR, X)
        d = pow_up(2, 1, a, b)                       # (1/2)^alpha upper
        res[('f', a, b)] = rep(f"B(1/2,{a}/{b}) = 2^-a Pi(a)", cdiv(P * d, ONE), tail)
        if (a, b) == (70, 1):
            rep("sup_{d<=1/2} B(d,70)/d = 2^-69 Pi(70)", cdiv(P * d, ONE) * 2, tail)
            Pint = Pi_up_int(70, 5, PR, X)
            print(f"   cross-check exact-power route Pi_[5,X](70): fx={P/ONE:.12e} pow={Pint/ONE:.12e}")
    # (b) tail: (9/10)^alpha Pi_{>31}(alpha)
    for (a, b) in [(3803, 20), (190, 1), (171, 1), (209, 1)]:
        P, tail = Pi_up(a, b, 37, PR, X)
        d = pow_up(10, 9, a, b)
        res[('t', a, b)] = rep(f"eps_tail(31,0.1) alpha={a}/{b}", cdiv(P * d, ONE), tail)
        if b == 1 and a == 190:
            Pint = Pi_up_int(190, 37, PR, X)
            print(f"   cross-check exact-power route Pi_[37,X](190): fx={P/ONE:.12e} pow={Pint/ONE:.12e}")
    # (b') eps_tail(43,0.08)
    P, tail = Pi_up(25387, 100, 47, PR, X); d = pow_up(25, 23, 25387, 100)
    rep("eps_tail(43,0.08) alpha=253.87", cdiv(P * d, ONE), tail)
