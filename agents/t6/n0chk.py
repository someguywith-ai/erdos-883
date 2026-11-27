from fractions import Fraction as F
from sympy import primerange
import math
M=F(19094549531,429033259200)
print(float(M))
# W(n)
def W(n):
    p=list(primerange(5,100));pr=1;w=0
    for x in p:
        pr*=x
        if pr<=n:w+=1
        else:break
    return w
for n in (140316,140317):
    q=F(n,6); w=W(n)
    lhs=(M-F(35,10**6))*q; print(n,w,float(lhs),4**w+16, lhs>=4**w+16)
for n in (85084,85085,1616614,1616615): print(n,W(n))
