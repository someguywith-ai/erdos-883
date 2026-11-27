# P1: exact least n for S1's small-kappa certificate (S1)  M_T(q) >= (513+5+4^W(n))/q + 1/200 + 1/20,
# bisection to granularity 1 on [24062, 24218] (same W=4 on that range; M_T(q) nondecreasing in q => monotone).
import subprocess,re,sys
from fractions import Fraction as Fr
def W(n):
    P=1;w=0
    for p in [5,7,11,13,17,19,23,29,31,37]:
        P*=p
        if P<=n: w+=1
        else: break
    return w
def ok(n,kmax='1/20'):
    out=subprocess.run(['python3','s1_smallk_cert.py',str(n),kmax,'1/200'],capture_output=True,text=True).stdout.strip().splitlines()[-1]
    M=Fr(re.search(r'WORST M_T = (-?\d+/?\d*) =',out).group(1)); q=Fr(n,6)
    need=(513+5+4**W(n))/q+Fr(1,200)+Fr(kmax)
    return M>=need,M,need
lo,hi=int(sys.argv[1]),int(sys.argv[2])
assert W(lo)==W(hi)
a=ok(lo); b=ok(hi); print(lo,a[0],float(a[1]-a[2]),hi,b[0],float(b[1]-b[2]),flush=True); assert (not a[0]) and b[0]
while hi-lo>1:
    mid=(lo+hi)//2; r=ok(mid); print(mid,r[0],'slack(q-units)',float(r[1]-r[2]),'demands',float((r[1]-r[2])*mid/6),flush=True)
    if r[0]: hi=mid
    else: lo=mid
r=ok(hi); print('S1 least n =',hi,'M_T=',r[1],'need=',r[2],'slack demands',float((r[1]-r[2])*hi/6))
r=ok(lo); print('n-1 =',lo,'fails: slack demands',float((r[1]-r[2])*lo/6))
