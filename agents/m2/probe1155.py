from math import gcd
from chain3 import longest_from
from test_forms import f
n=1200
A0=[x for x in range(1,n+1) if gcd(x,6)>1]
best=None
for U in ([385,455],[1153,1157],[5,7],[1151,1159],[5*7*11*3+0 if False else 1001,1007]):
    A=sorted(set(A0)-{1156}|set(U))
    odds=[x for x in A if x%2]; evs=[x for x in A if x%2==0]
    for y in U:
        L=longest_from(3,[x for x in odds if x!=y],evs)
        print(U,y,L,'need',n//6-1)
