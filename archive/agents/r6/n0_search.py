# float bisection on n for the criterion  (M(n)-TAIL)*n/6 >= 4^W+RES , M = min(explicit, bulk, strip) frozen-at-n model.
import subprocess,sys,json,os,re
import w2 as W2mod
EMODE=os.environ.get('EMODE','W'); 
LIM=sys.argv[1]; lo=int(sys.argv[2]); hi=int(sys.argv[3]); RES=int(sys.argv[4]); TAIL=float(sys.argv[5]); cT=sys.argv[6] if len(sys.argv)>6 else '799'; cU=sys.argv[7] if len(sys.argv)>7 else '533'
S='/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad'
def W(n):
    pr=1;w=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        if pr*p<=n: pr*=p;w+=1
        else: break
    return w
cache={}
def ev(n):
    if n in cache: return cache[n]
    env=dict(os.environ,LIMIT=LIM,OUT=f'{S}/lim_{n}.json',NP='3')
    o=subprocess.run(['python3','cert_atoms.py','float',str(n),cU,cT,'6.1e-6'],capture_output=True,text=True,env=env).stdout
    m=re.search(r'explicit worst ([-\d.]+).*bulk worst ([-\d.]+).*strip worst ([\d.]+)',o)
    e,b,s=map(float,m.groups()); M=min(e,b); E=4**W(n) if EMODE=='W' else 2**W2mod.W2(n); ok=(M-TAIL)*n/6>=E+RES
    cache[n]=(e,b,s,ok); print(n,e,b,s,'need',(E+RES)/(n/6)+TAIL,'OK' if ok else 'FAIL',flush=True); return cache[n]
assert not ev(lo)[3] and ev(hi)[3]
while hi-lo>1:
    mid=(lo+hi)//2
    if ev(mid)[3]: hi=mid
    else: lo=mid
print('first OK n =',hi,' last fail',lo)
