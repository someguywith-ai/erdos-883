"""Hill-climbing adversary against the monotone-chain criterion (Theorem 4 forms W/P).
slack(A) = best certificate length - required length; negative => criterion fails for m=floor(n/6)
(criterion is monotone in m: prefixes of chains are chains)."""
import random, sys, bisect
from math import gcd
from test_forms import f

def longest_all(od, evs):
    """L[i] = longest increasing chain starting at od[i] (computed backwards)."""
    M = len(od); L = [0]*M
    for i in range(M-1, -1, -1):
        xi = od[i]; best = 0
        lo = bisect.bisect_right(evs, xi)
        cand = [e for e in evs[lo:] if gcd(e, xi) == 1]
        for j in range(i+1, M):
            if L[j] + 1 <= best: continue
            xj = od[j]
            for e in cand:
                if e > xj: break
                if gcd(e, xj) == 1:
                    best = L[j] + 1; break
        L[i] = best
    return L

def slack(n, A):
    q = n // 6
    odds = sorted(x for x in A if x % 2); evs = sorted(x for x in A if x % 2 == 0)
    pw = [e for e in evs if e & (e-1) == 0]
    units = [x for x in odds if x % 3]
    best = -10**9
    if 1 in A:
        L = longest_all(odds, evs)
        best = max(best, L[0] - q)
    if pw:
        w = pw[0]
        for y in units:
            od = [x for x in odds if x != y]
            L = longest_all(od, evs)
            for i, x0 in enumerate(od):
                if x0 > w and gcd(x0, y) == 1:
                    best = max(best, L[i] - (q - 1))
            if best >= 0: return best
    return best

def mutate(n, A, rng):
    A = set(A)
    allU = [x for x in range(1, n+1) if gcd(x, 6) == 1]
    allA0 = [x for x in range(1, n+1) if gcd(x, 6) > 1]
    for _ in range(rng.randint(1, 3)):
        t = rng.randrange(3)
        if t == 0:  # add unit + delete A0 element
            u = rng.choice(allU); d = rng.choice(allA0)
            if u not in A and d in A: A.add(u); A.discard(d)
        elif t == 1:  # remove unit (keep >=1) + restore A0 element
            Us = [x for x in A if gcd(x, 6) == 1]; Ds = [x for x in allA0 if x not in A]
            if len(Us) > 1 and Ds: A.discard(rng.choice(Us)); A.add(rng.choice(Ds))
        else:  # swap within class
            if rng.random() < .5:
                Us = [x for x in A if gcd(x, 6) == 1]; u2 = rng.choice(allU)
                if u2 not in A: A.discard(rng.choice(Us)); A.add(u2)
            else:
                Ds = [x for x in allA0 if x not in A]
                if Ds:
                    d2 = rng.choice([x for x in A if gcd(x, 6) > 1]); A.add(rng.choice(Ds)); A.discard(d2)
    return sorted(A)

if __name__ == "__main__":
    seed, n, iters = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    allU = [x for x in range(1, n+1) if gcd(x, 6) == 1]
    A0 = [x for x in range(1, n+1) if gcd(x, 6) > 1]
    k = rng.randint(1, len(allU)//3 + 1)
    A = sorted(set(A0) - set(rng.sample(A0, k-1)) | set(rng.sample(allU, k)))
    s = slack(n, A); bestA = A
    for it in range(iters):
        B = mutate(n, bestA, rng)
        assert len(B) == f(n) + 1
        sB = slack(n, B)
        if sB <= s:
            s, bestA = sB, B
        if s < 0: break
    U = [x for x in bestA if gcd(x, 6) == 1]; D = [x for x in A0 if x not in bestA]
    print('n=%d seed=%d slack=%d k=%d U=%s D=%s' % (n, seed, s, len(U), U, D))
