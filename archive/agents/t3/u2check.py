from sympy import primerange
for n in (10**3,10**5,10**7):
    ps=list(primerange(n//3+1,n//2+1)); ps=[p for p in ps if p>n/3 and p<=n/2]; S=set(ps)
    good=sum(1 for p in ps if p%15 not in (7,8)); forced=len(ps)-good; tw=sum(1 for p in ps if p+2 in S)
    print(n,"|P2|",len(ps),"forced",forced,"twins",tw,"U2",good-tw,"k_max",(good-tw)//4)
