# U1 negative controls: verify() must reject corrupted cycles; strategy with a non-coprime defect partner must fail.
import random, math
from math import gcd
import u1_realA as R
rng = random.Random(3); bad_conn = bad_def = n_tests = 0
for n in (300, 900, 2000):
    Wd = R.World(n); q = Wd.q; fq = math.floor(q)
    for _ in range(10):
        k = rng.randint(math.ceil(0.3 * float(q)), fq)
        U, TA, delE, Aset = R.build_A(Wd, k, 0, 'lowcert', 'heavy', 'smooth', rng)
        out, _ = R.strategy(Wd, U, TA, delE, fq, 'light'); cyc = out[0]
        full, lg = R.complete(Wd, Aset, cyc); assert R.verify(Aset, full, fq)
        n_tests += 1
        # (1) replace a connector by an even sharing a prime with a neighbour
        f2 = list(full); i = 2; a = f2[i - 1]; p = R.primes5(a)[0] if R.primes5(a) else None
        if p:
            cand = [x for x in range(2 * p, n + 1, 2 * p) if x not in f2]
            if cand: f2[i] = cand[0]; bad_conn += (not R.verify(Aset, f2, fq))
        # (2) defect edge to a T sharing a prime with u*
        ustar = full[0]; ps = R.primes5(ustar)
        if ps:
            T_bad = [x for x in TA if gcd(x, ustar) > 1 and x not in full]
            if T_bad:
                f3 = list(full); f3[1] = T_bad[0]; bad_def += (not R.verify(Aset, f3, fq)); att = globals().get("att", 0) + 1; globals()["att"] = att
print("defect attempts", globals().get("att",0)); print("valid cycles", n_tests, "corrupted-connector rejected", bad_conn, "bad-defect rejected", bad_def)
