"""Counterexample to the pure monotone-chain criterion at n=17220 (two intrinsically bad 16-gaps).
Not a counterexample to Erdos #883 -- only to the 'monotone chain lemma'."""
from math import gcd
from hill import slack, longest_all
from test_forms import f
n = 17220
A0 = [x for x in range(1, n+1) if gcd(x, 6) > 1]
D = [12819, 12825, 17205, 17211]
U = [12815, 17215, 5, 7, 11]
A = sorted(set(A0) - set(D) | set(U))
assert len(A) == f(n) + 1
for (x, y) in ((12815, 12831), (17199, 17215)):
    assert all(gcd(e, x*y) > 1 for e in range(x+1, y, 2)), (x, y)
    assert not any(x < z < y for z in A if z % 2)
print('n', n, 'q', n//6, '|T|', (n+3)//6)
print('slack (>=0 means criterion succeeds at m=q):', slack(n, A))
