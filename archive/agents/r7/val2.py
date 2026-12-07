import random,subprocess,os
random.seed(5); bad=0; tot=0; kc=0
for t in range(120):
    n=random.randint(14,22); m=random.randint(1,3); bud=random.randint(1,6)
    W=sum(1<<i for i in range(n) if random.random()<0.75)
    a=subprocess.run(['./brute2',str(n),str(bud),str(m),str(W)],capture_output=True,text=True).stdout.strip()
    env=dict(os.environ,WMASK=str(W),BUD=str(bud))
    b=subprocess.run(['./kill2',str(n),'0','0',str(m),str(m)],capture_output=True,text=True,env=env).stdout
    b='KILLABLE' if 'KILLABLE' in b else 'none'
    tot+=1; kc+=(a=='KILLABLE')
    if a!=b: bad+=1; print('MISMATCH',n,m,bud,W,a,b)
print('tests',tot,'killable',kc,'mismatches',bad)
