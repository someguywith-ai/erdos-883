import subprocess,sys,os,re,json
S='/home/user/erdos883/agents/o1/tmp'
import w2
LIM=sys.argv[1]; a=int(sys.argv[2]); b=int(sys.argv[3]); st=int(sys.argv[4]); RES=int(sys.argv[5]); Mc=os.environ.get('MC','200'); tag=sys.argv[6]
for n in range(a,b+1,st):
    env=dict(os.environ,LIMIT=LIM,OUT=f'{S}/sc_{tag}_{n}.json',NP='1')
    subprocess.run(['python3','cert_s2.py','float',str(n),'533','799','6.1e-6',Mc],capture_output=True,text=True,env=env)
    need=(2**w2.W2(n)+RES)*6/n+3.5e-5
    o=subprocess.run(['python3','adj_margin.py',str(n),f'{S}/sc_{tag}_{n}.json',repr(need)],capture_output=True,text=True,env=env).stdout
    e,bk=map(float,re.findall(r'worst adjusted margin ([\d.\-]+)',o)); g=(min(e,bk)-need)*n/6
    runs=re.findall(r'max RUNS (\d+)',o)
    print(n,'gap*q=%.3f'%g,'runs',runs,'OK' if g>=0 else 'FAIL',flush=True)
    os.remove(f'{S}/sc_{tag}_{n}.json')
