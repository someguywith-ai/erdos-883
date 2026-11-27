# P1: W2 breakpoints n_k = min{n : W2(n) >= k} (exact, bisection on the monotone W2), W breakpoints, and the tail
# supremum sup_{n >= N_T} e(n)*N_T/n used for the single reference certificate covering all n >= N_T = n_11.
from p1core import W2, Wn
from fractions import Fraction as F
from math import isqrt
def first(k, f):
    lo, hi = 1, 1
    while f(hi) < k: hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if f(mid) >= k: hi = mid
        else: lo = mid
    return hi
P5 = [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
nk = {k: first(k, W2) for k in range(8, 14)}
for k, v in nk.items(): print('W2 >=', k, 'from n =', v, '; check W2(n-1) =', W2(v-1), '; 2^k*6/n_k =', float(F(2**k*6, v)))
for w in range(4, 9):
    print('W >=', w, 'from n =', first(w, Wn))
NT = nk[11]
# for k >= 14: n_k^2 >= prod A * prod B >= P_k (product of the first k primes >= 5), so 2^k/n_k <= 2^k/sqrt(P_k), decreasing in k
def Pk(k):
    p = 1
    for x in P5[:k]: p *= x
    return p
cands = [F(2**k * NT, nk[k]) for k in range(11, 14)]
b14 = F(2**14 * NT, isqrt(Pk(14)))     # isqrt(P) <= sqrt(P) -> upper bound
print('e(n)*N_T/n sup candidates k=11,12,13:', [float(c) for c in cands], '; k>=14 bound:', float(b14))
print('sqrt(p_{k+1}) >= 2 for all k, so 2^k/sqrt(P_k) is nonincreasing; sup e(n) N_T / n over n >= N_T =', max(cands + [b14]))
# existence threshold: (2^{W(n)}+2)/n over n >= N_T, piecewise: max at starts of W-plateaus
Wst = {w: first(w, Wn) for w in range(6, 12)}
th = [F(2**max(5, Wn(NT)) + 2, NT)] + [F(2**w + 2, Wst[w]) for w in range(7, 12) if Wst[w] > NT]
print('THR coef sup over n>=N_T (times N_T):', float(max(th) * NT), ' (W(N_T) =', Wn(NT), ')')
