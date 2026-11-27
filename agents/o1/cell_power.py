# power check: same harness but drop RUNS (or deficit) from the bound -> must find positive X if the test has teeth
import random
from fractions import Fraction as F
import cell_test as C
orig=C.runs_at
for mode in ('noruns','nodef'):
    w={'T':-99,'B':-99}
    if mode=='noruns': C.runs_at=lambda ch,v:0
    else: C.runs_at=orig
    rng=random.Random(5)
    for tr in range(600):
        M=rng.choice([6,10,17,40]); N=rng.randint(M,M*rng.choice([1,2,5,30])); V=C.stepV(M,rng,rng.choice([2,3,5,12]))
        eL=F(rng.randint(50,100),100); eR=F(rng.randint(50,100),100)
        for fam in ('T','B'):
            x=C.one(V,N,M,fam,eL,eR,lambda x:x)
            if mode=='nodef': x+= F(N,M)*(2 if fam=='B' else 1)
            w[fam]=max(w[fam],float(x))
    print(mode,'max X',w)
