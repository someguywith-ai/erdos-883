import random, sys, bisect
from math import gcd
from test_forms import rand_A, f

def longest_from(start, odds, evs):
    """longest increasing chain starting at `start` (must be in odds)."""
    od = [x for x in odds if x >= start]
    M = len(od)
    L = [-1]*M; L[0] = 0
    for j in range(1, M):
        xj = od[j]
        best = -1
        for i in range(j):
            if L[i] < 0 or L[i] + 1 <= best: continue
            xi = od[i]
            lo = bisect.bisect_right(evs, xi); hi = bisect.bisect_left(evs, xj)
            for e in evs[lo:hi]:
                if gcd(e, xi*xj) == 1:
                    best = L[i] + 1; break
        L[j] = best
    return max(L)

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2]); nmax = int(sys.argv[3])
    worst = {}
    for trial in range(T):
        n = rng.randint(12, nmax)
        A = rand_A(n, rng)
        if 2 not in A or 3 not in A: continue
        odds = sorted(x for x in A if x % 2); evs = sorted(x for x in A if x % 2 == 0)
        units = [x for x in odds if x % 3]
        y = 1 if 1 in A else max(units)
        Lc = longest_from(3, [x for x in odds if x != y], evs)
        a = sum(1 for x in range(1, n+1) if x % 2 == 0 and x not in A)
        slack = Lc - (n//6 - 1)
        key = slack
        worst[key] = worst.get(key, 0) + 1
        if slack < 0:
            print('NEG n=%d slack=%d a=%d U=%s D=%s' % (n, slack, a, units, [x for x in range(1,n+1) if gcd(x,6)>1 and x not in A]))
    print(sorted(worst.items())[:15])
