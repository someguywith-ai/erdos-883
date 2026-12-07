import random, sys
from math import gcd
from chain_explore import *

def rand_A(n, rng):
    U_all = [x for x in range(1, n+1) if gcd(x, 6) == 1]
    A0 = [x for x in range(1, n+1) if gcd(x, 6) > 1]
    N = len(U_all)
    mode = rng.randrange(4)
    k = rng.choice([1, 2, 3, rng.randint(1, N), rng.randint(1, max(1, N//4))])
    if mode == 0: U = rng.sample(U_all, k)
    else:
        # prefer units with small rho (many prime factors)
        w = sorted(U_all, key=lambda u: sum(1 for p in range(5, u+1) if u % p == 0 and all(p % q for q in range(2, int(p**.5)+1))), reverse=True)
        U = w[:k] if mode == 1 else rng.sample(w[:max(k, N//2)], k)
    dmode = rng.randrange(4)
    if dmode == 0: D = rng.sample(A0, k-1)
    elif dmode == 1:
        T = [x for x in A0 if x % 6 == 3]; D = rng.sample(T, min(k-1, len(T)))
        D += rng.sample([x for x in A0 if x not in D], k-1-len(D))
    elif dmode == 2:
        E = [x for x in A0 if x % 2 == 0]; D = rng.sample(E, k-1)
    else:
        # delete connectors tau+1, tau+5 and small powers of 2
        pref = [x for x in A0 if x % 6 in (4, 2)]
        pref.sort(key=lambda x: (x & (x-1)) != 0)
        D = pref[:k-1] if rng.random() < .5 else rng.sample(pref, k-1)
    A = sorted(set(A0) - set(D) | set(U))
    assert len(A) == f(n) + 1
    return A

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    fails = 0; stats = {}
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
        n = rng.randint(12, 150)
        A = rand_A(n, rng)
        odds, evs, step, R = analyse(n, A)
        for m in range(1, n//6 + 1):
            r = forms(n, A, m, odds, evs, R)
            stats[r] = stats.get(r, 0) + 1
            if r is None:
                fails += 1
                if fails < 15:
                    U = [x for x in A if gcd(x, 6) == 1]
                    D = [x for x in range(1, n+1) if gcd(x, 6) > 1 and x not in A]
                    print('FAIL n=%d m=%d U=%s D=%s maxchain=%d' % (n, m, U, D, maxchain(R)))
    print(stats, 'fails', fails)
    