# For even d: is there odd x (x and x+d arbitrary odd integers) s.t. no even e in (x,x+d)
# is coprime to x(x+d)?  Only primes p<d matter (p | e-x and p | x  => p | e-x < d).
from math import gcd
from itertools import product
def primes(m): return [p for p in range(3, m) if all(p % q for q in range(2, int(p**.5)+1))]
def bad_exists(d, xmax=None):
    # search x over residues mod prod of odd primes < d via brute force on x up to L
    import math
    P = 1
    for p in primes(d): P *= p
    L = 2*P  # x odd, pattern periodic mod 2P
    for x in range(1, L, 2):
        y = x + d
        if all(gcd(e, x*y) > 1 for e in range(x+1, y, 2)):
            return x
    return None
for d in range(2, 24, 2):
    print(d, bad_exists(d))
