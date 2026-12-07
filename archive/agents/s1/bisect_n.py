import subprocess,re
from fractions import Fraction as Fr
def W(n):
    P=1;w=0
    for p in [5,7,11,13,17,19,23,29,31,37]:
        P*=p
        if P<=n: w+=1
        else: break
    return w
def ok(n,kmax='1/20'):
    out=subprocess.run(['python3','smallk_cert.py',str(n),kmax,'1/200'],capture_output=True,text=True).stdout.strip().splitlines()[-1]
    M=Fr(re.search(r'WORST M_T = (-?\d+/?\d*) =',out).group(1)); q=Fr(n,6)
    need=(513+5+4**W(n))/q+Fr(1,200)+Fr(kmax)
    return M>=need,float(M),float(need)
if __name__!="__main__": raise SystemExit
lo,hi=20000,30000
while hi-lo>100:
    mid=(lo+hi)//2
    r=ok(mid)
    print(mid,r,flush=True)
    if r[0]: hi=mid
    else: lo=mid
print('threshold between',lo,hi)
for km in ['1/10','1/5','3/10']:
    print('kmax',km,'n=140317',ok(140317,km),flush=True)
