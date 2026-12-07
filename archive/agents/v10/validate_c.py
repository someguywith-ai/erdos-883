"""Cross-validate the C checker ./chk (with pruning) against element-level brute force (cyc.find_cycle_set)."""
import random, subprocess
from cyc import find_cycle_set, rad
from adversarial2 import mkline
p=subprocess.Popen(['./chk'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
rng=random.Random(7); bad=0; tot=0; neg=0
for t in range(1500):
    n=rng.choice(range(12,31))
    k=rng.randint(n//2,n)
    # bias toward multiples of 2 or 3
    M=[x for x in range(1,n+1) if x%2==0 or x%3==0]; U=[x for x in range(1,n+1) if x%2 and x%3]
    A=rng.sample(M,rng.randint(len(M)//2,len(M)))+rng.sample(U,rng.randint(0,min(3,len(U))))
    p.stdin.write(mkline(n,A)+"\n"); miss=set(map(int,p.stdout.readline().split()[1:]))
    for m in range(1,n//6+1):
        c=find_cycle_set(A,2*m+1); tot+=1; neg+=(c is None)
        if (c is None)!=(m in miss): bad+=1; print('MISMATCH',n,sorted(A),m)
print('C checker vs brute force: cases',tot,'negatives',neg,'mismatches',bad)
