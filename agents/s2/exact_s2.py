import subprocess,sys,os,re
from fractions import Fraction as Fr
S='/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad'
LIM=sys.argv[1]; cT=sys.argv[2]; cU=sys.argv[3]; RES=int(sys.argv[4]); TAIL=Fr(35,10**6)
def W(n):
    pr=1;w=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        if pr*p<=n: pr*=p;w+=1
        else: break
    return w
for n in map(int,sys.argv[5:]):
    env=dict(os.environ,LIMIT=LIM,OUT=f'{S}/lim_{n}.json',NP='3')
    subprocess.run(['python3','cert_s2.py','float',str(n),cU,cT,'6.1e-6'],capture_output=True,text=True,env=env)
    o=subprocess.run(['python3','cert_s2.py','exact',str(n),cU,cT,'6.1e-6'],capture_output=True,text=True,env=env).stdout
    m=re.search(r'explicit worst margin (\S+) = .*bulk worst (\S+) = .*strip worst ([\d.]+)',o)
    e,b=Fr(m.group(1)),Fr(m.group(2)); M=min(e,b)
    lhs=(M-TAIL)*Fr(n,6); import w2 as W2m; rhs=2**W2m.W2(n)+RES
    print(n,'explicit',float(e),'bulk',float(b),'strip',m.group(3),'| (M-tau)q =',float(lhs),'need',rhs,'OK' if lhs>=rhs else 'FAIL',flush=True)
