import subprocess,sys,os,re
S='/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad'
RES=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3]); LIM=sys.argv[4]
import w2
def ok(n):
    env=dict(os.environ,LIMIT=LIM,OUT=f'{S}/adj_{n}.json',NP='3')
    subprocess.run(['python3','cert_s2.py','float',str(n),'533','799','6.1e-6'],capture_output=True,text=True,env=env)
    need=(2**w2.W2(n)+RES)*6/n+3.5e-5
    o=subprocess.run(['python3','adj_margin.py',str(n),f'{S}/adj_{n}.json',repr(need)],capture_output=True,text=True).stdout
    m=re.findall(r'worst adjusted margin ([\d.\-]+)',o); e,b=map(float,m)
    r=min(e,b)>=need; print(n,e,b,'need',need,'OK' if r else 'FAIL',flush=True); return r
assert not ok(lo) and ok(hi)
while hi-lo>1:
    mid=(lo+hi)//2
    if ok(mid): hi=mid
    else: lo=mid
print('RES',RES,'adjusted-allowance first OK n =',hi)
