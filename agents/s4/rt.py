import random,subprocess,sys
random.seed(int(sys.argv[1])); T=int(sys.argv[2])
agree=0;kill=0;none=0;byM={}
for t in range(T):
    n=random.randint(30,47); m=random.randint(1,7); L=2*m+1
    k=random.randint(max(L,14),22)
    W=random.sample(range(n),k); mask=sum(1<<i for i in W)
    bud=random.randint(1,min(7,k))
    env=dict(__import__('os').environ,WMASK=str(mask),BUD=str(bud),CAP=random.choice(['0','3','100']),SYM=random.choice(['0','1']))
    a=subprocess.run(['./hs',str(n),str(m),str(m)],env=env,capture_output=True,text=True).stdout
    a='KILLABLE' if 'KILLABLE' in a else 'none'
    b=subprocess.run(['./bf',str(n),str(mask),str(bud),str(m)],capture_output=True,text=True).stdout.strip()
    ok=(a==b); byM.setdefault(m,[0,0,0]); byM[m][0]+=1; byM[m][1]+= (b=='KILLABLE'); 
    if not ok: print('MISMATCH',n,mask,bud,m,a,b)
    agree+=ok
print(agree,T,sorted(byM.items()))
