from fractions import Fraction as F
def W(n):
    ps=[p for p in range(5,100) if all(p%d for d in range(2,p))]
    pr=1;w=0
    for p in ps:
        if pr*p<=n: pr*=p;w+=1
        else: break
    return w
m=F(3557,57000); C=799
def n0(rhs, mm=m):
    # smallest n s.t. (mm-3.5e-5)*n/6 > rhs(W(n)) ; scan with monotone W
    import math
    lo=None
    for n in range(10000,3000000):
        if (float(mm)-3.5e-5)*n/6 > rhs(W(n)): 
            return n
for name,r in [("3C+4W+9",lambda w:3*C+4*w+9),("10*(3C+4W+9)",lambda w:10*(3*C+4*w+9)),
 ("3C+4^W+9",lambda w:3*C+4**w+9),("10*(3C+4^W+9)",lambda w:10*(3*C+4**w+9)),("(5/3)C*?..",lambda w:C*5/3+4**w+9),
 ("2C/3*? 2C+... ",lambda w:(2*C+C)+4**w+9)]:
    print(name,n0(r))
print([ (n,W(n)) for n in (355617,85085,1616615)])
