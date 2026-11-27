import random, sys
from math import gcd
from chain_explore import *
from test_forms import rand_A
rng = random.Random(int(sys.argv[1])); T = int(sys.argv[2]); nmax = int(sys.argv[3])
fails = 0; stats = {}
for trial in range(T):
    n = rng.randint(12, nmax)
    A = rand_A(n, rng)
    res = forms2(n, A, range(1, n//6+1))
    for m, r in res.items():
        stats[r] = stats.get(r, 0) + 1
        if r is None:
            fails += 1
            if fails < 25:
                U = [x for x in A if gcd(x, 6) == 1]
                D = [x for x in range(1, n+1) if gcd(x, 6) > 1 and x not in A]
                print('FAIL n=%d m=%d U=%s D=%s' % (n, m, U, D))
print(stats, 'fails', fails)
