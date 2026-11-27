import random
random.seed(7)
def P(x):   # x ascending, returns dict index->product for A_i,B_i
    N=len(x); A={}; B={}
    for i in range(1,N//2+1): A[i]=x[N-i]*x[i-1]            # x_{N+1-i} x_i
    for i in range(1,(N+1)//2): B[i]=x[i-1]*x[N-i-1]         # x_i x_{N-i}
    return A,B
def pairs_seq(x):
    N=len(x); seq=[0]*N
    H=x[::-1][:(N+1)//2]; L=x[:N//2]
    seq[0::2]=H; seq[1::2]=L
    return sorted(seq[i]*seq[i+1] for i in range(N-1))
bad=0
for t in range(30000):
    N=random.randint(2,14); x=sorted(random.random()+0.1 for _ in range(N))
    A,B=P(x)
    assert sorted(list(A.values())+list(B.values()))==pairs_seq(x) or abs(sum(A.values())+sum(B.values())-sum(pairs_seq(x)))<1e-9
    s=random.randint(0,N-1)
    # y sorted, size Np=N-s with y_i >= x_{s+i}
    Np=N-s
    y=sorted(x[s+i]+random.random()*0.3 for i in range(Np))
    y=[max(y[i],x[s+i]) for i in range(Np)]; y.sort()
    if any(y[i]<x[s+i] for i in range(Np)): continue
    A2,B2=P(y)
    for i,v in A2.items():
        if not (i in A and v>=A[i]-1e-12): bad+=1
    for i,v in B2.items():
        if not (i in B and v>=B[i]-1e-12): bad+=1
    # P1: pointwise larger same size
    z=[xi+random.random() for xi in x]; z.sort()
    A3,B3=P(z)
    assert all(A3[i]>=A[i] for i in A) and all(B3[i]>=B[i] for i in B)
print("P1/P2 injection violations:",bad)
