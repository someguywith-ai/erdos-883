import subprocess,sys,os,re
S='/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad'
import w2
LIM=sys.argv[1]; a=int(sys.argv[2]); b=int(sys.argv[3]); st=int(sys.argv[4]); RES=int(sys.argv[5])
bad=[]
for n in range(a,b+1,st):
    env=dict(os.environ,LIMIT=LIM,OUT=f'{S}/scan_{n}.json',NP='3')
    subprocess.run(['python3','cert_s2.py','float',str(n),'533','799','6.1e-6'],capture_output=True,text=True,env=env)
    need=(2**w2.W2(n)+RES)*6/n+3.5e-5
    o=subprocess.run(['python3','adj_margin.py',str(n),f'{S}/scan_{n}.json',repr(need)],capture_output=True,text=True).stdout
    e,bk=map(float,re.findall(r'worst adjusted margin ([\d.\-]+)',o)); g=(min(e,bk)-need)*n/6
    print(n,'gap*q=%.2f'%g,'OK' if g>=0 else 'FAIL',flush=True)
    os.remove(f'{S}/scan_{n}.json')
    if g<0: bad.append(n)
print('scan',a,b,st,'RES',RES,'failures:',bad)
