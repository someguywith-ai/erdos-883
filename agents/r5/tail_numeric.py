import math
from fractions import Fraction as F
beta=1.46e-6
# F3: 12*beta*(2s)^70 <= 48*beta*s^2 *(2s)^68 ; check sup over s in (0,1/2] of 12 B(s)/s^2 and 144 beta..
print("12*beta*4 =",12*beta*4,"  need psi>=1.9999 s^2:",2-12*beta*4)
print("36*B(s)/s^2 max (s=1/2):",36*beta*4, "-> need e <= (2-2.1e-4) q s^2 =",2-36*beta*4)
# monotonicity of psi(s)=2s^2-12beta(2s)^70 on (0,1/2]: psi'(s)=4s-1680*beta*(2s)^69 >0 ? check min of psi'/s
mn=min(4-1680*beta*2**69*s**68 for s in [i/10000 for i in range(1,5001)]); print("min psi'/s (>0 needed):",mn)
# (T*) : 1.9997*q*delta0^2 >= 4^W ; delta0 = 0.5*(2 n beta)^(-1/70) ; check all n>=37182145 via crude W bound and exact W at primorials
def W_of(n):
    ps=[p for p in range(5,400) if all(p%d for d in range(2,int(p**.5)+1))]
    pr=1;w=0
    for p in ps:
        if pr*p<=n: pr*=p; w+=1
        else: break
    return w
def lhs(n): return 1.9997*(n/6)*0.25*(2*n*beta)**(-2/70)
for n in [37182145,10**8,10**9,10**12,10**20,10**50,10**100,10**1000]:
    # use logs
    ln=math.log(n)
    lhs_log=math.log(1.9997/24)+ln-(2/70)*(math.log(2*beta)+ln)
    W=None
    rhs_crude=math.log(4)+ (math.log(4)/math.log(7))*(ln-math.log(5))
    print(f"n=1e{ln/math.log(10):.1f}  log LHS={lhs_log:.2f}  log RHS(crude 4(n/5)^.7124)={rhs_crude:.2f}  ok={lhs_log>rhs_crude}")
# exact W check at primorial boundaries
import itertools
ps=[5,7,11,13,17,19,23,29,31,37,41,43,47]
pr=1
for i,p in enumerate(ps):
    pr*=p; n=pr; W=i+1
    print("n=P_%d=%d: LHS=%.3e vs 4^W=%d  ratio %.1f"%(W,n,lhs(n),4**W,lhs(n)/4**W))
# tail demand count at 1/2:
eps2=1.4513e-6
print("2*c(1/2)/q coefficient: 24*eps2 =",24*eps2, " (dossier 3.5e-5)")
print("c(1/2)/q = 12*eps2 =",12*eps2)
# smallest n with a vertex rho<1/2 (units) & T
print("min unit with rho<1/2:",5*7*11*13*17*19*23, " T:",3*5*7*11*13*17*19*23)
r=1
for p in (5,7,11,13,17,19,23): r*=1-1/p
print("rho(5..23)=",r)
