import random
def hall(L,c): 
    L=sorted(L); return all(v-(i+1)>=c for i,v in enumerate(L))
def iseq(x):
    x=sorted(x);n=len(x);s=[None]*n; s[0::2]=x[::-1][:(n+1)//2]; s[1::2]=x[:n//2]; return s
def pairs(x):
    s=iseq(x); return [s[i]*s[i+1] for i in range(len(s)-1)]
def dom(Yl,Xl): # injection domination of Xl by Yl (same or larger): sorted compare on |Xl|
    Y=sorted(Yl);X=sorted(Xl); return len(Y)>=len(X) and all(Y[i]>=X[i] for i in range(len(X)))
random.seed(1); bad_new=0;bad_old=0;tot=0
for _ in range(200000):
    s=random.randint(0,4);c=random.randint(0,4);N=random.randint(1,12)
    X=[random.uniform(0,3)+i+1+c+s for i in range(N)]
    Xp=[x+random.choice([0,0,random.uniform(0,5)]) for x in X]
    # old: extras >= s ; new >= s+c
    for mode in ('new','old'):
        base=s+c if mode=='new' else s
        Z=[base+random.choice([0,0,random.uniform(0,3)]) for _ in range(s)]
        ok=hall(Xp+Z,c)
        if mode=='new': bad_new+= (not ok)
        else: bad_old+=(not ok)
    tot+=1
print('shift lemma new-form violations',bad_new,'old-form violations',bad_old,'of',tot)
# L4 tests
v=[0,0,0]
for _ in range(100000):
    N=random.randint(3,14); x=sorted(random.uniform(0.5,1) for _ in range(N))
    s=random.randint(1,N-2)
    # (b) remove s lowest
    P=pairs(x); Pb=pairs(x[s:]); 
    if not dom(Pb,[p for p in P][:0] or sorted(P)[:len(Pb)] if False else P[:0]) : pass
    # inj-dom: exists injection from P into Pb? no: Pb has fewer; claim Pb is dominated-sublist: Pb[p]>=P[p] for p<=len(Pb)-1 positionwise
    if not all(Pb[i]>=P[i]-1e-15 for i in range(len(Pb))): v[0]+=1
    # (b') remove s highest: should be able to fail
    Ph=pairs(x[:N-s]); 
    if not all(Ph[i]>=P[i]-1e-15 for i in range(len(Ph))): v[1]+=1
    # (c) add element >= max
    y=x+[random.uniform(x[-1],1)]; Py=pairs(y)
    if not all(Py[i]>=P[i]-1e-15 for i in range(len(P))): v[2]+=1
print('L4(b) violations',v[0],' remove-highest "violations" (expected >0)',v[1],' L4(c) violations',v[2])
