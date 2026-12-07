import subprocess,sys
from fractions import Fraction as Fr
def W(n):
    P=1;w=0
    for p in [5,7,11,13,17,19,23,29,31,37]:
        P*=p
        if P<=n: w+=1
        else: break
    return w
for n in [1500,2500,4000,6000,8000,12000,20000,30000,50000,85085,140317]:
    out=subprocess.run(['python3','smallk_cert.py',str(n),'1/20','1/200'],capture_output=True,text=True).stdout
    last=out.strip().splitlines()[-1]; M=Fr(last.split('=')[1].split('=')[0].strip()) if False else None
    import re
    m=re.search(r'WORST M_T = (-?\d+/?\d*) =',last); M=Fr(m.group(1))
    q=n/6; need=(513+5+4**W(n))/q+Fr(1,200)+Fr(1,20)
    print(n,'W',W(n),'M_T',float(M),'need M>=',float(need),'OK' if M>=need else 'FAIL',flush=True)
