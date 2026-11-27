import subprocess,sys,os,re
S='/home/user/erdos883/agents/o1/tmp'
import w2
LIM=sys.argv[1]; lo=int(sys.argv[2]); hi=int(sys.argv[3]); RES=int(sys.argv[4]); tag=sys.argv[5]; Mc=os.environ.get('MC','200')
def gap(n):
    env=dict(os.environ,LIMIT=LIM,OUT=f'{S}/bs_{tag}_{n}.json',NP='1')
    subprocess.run(['python3','cert_s2.py','float',str(n),'533','799','6.1e-6',Mc],capture_output=True,text=True,env=env)
    need=(2**w2.W2(n)+RES)*6/n+3.5e-5
    o=subprocess.run(['python3','adj_margin.py',str(n),f'{S}/bs_{tag}_{n}.json',repr(need)],capture_output=True,text=True,env=env).stdout
    e,bk=map(float,re.findall(r'worst adjusted margin ([\d.\-]+)',o)); g=(min(e,bk)-need)*n/6
    os.remove(f'{S}/bs_{tag}_{n}.json'); print(n,'gap*q=%.3f'%g,flush=True); return g
assert gap(lo)<0 and gap(hi)>=0
while hi-lo>1:
    mid=(lo+hi)//2
    if gap(mid)>=0: hi=mid
    else: lo=mid
print(tag,'first OK n =',hi,flush=True)
