import w2
def Wn(n):
    pr=1;w=0
    for p in w2.PR:
        if pr*p<=n: pr*=p;w+=1
        else: break
    return w
def bis(f,lo,hi):   # first n with f(n)>=target handled outside
    pass
print('n, W(n), 2W(n), W(n^2), W2(n), 2^W2, 4^W')
for n in (33648,33649,84590,85084,85085,140317,187890,187891,1113958,1113959,7159294,7159295):
    print(n,Wn(n),2*Wn(n),Wn(n*n),w2.W2(n),2**w2.W2(n),4**Wn(n))
# exact breakpoints of W2: first n with W2>=w  (binary search, W2 monotone nondecreasing)
for w in (8,9,10,11):
    lo,hi=1000,10**8
    while lo+1<hi:
        mid=(lo+hi)//2
        if w2.W2(mid)>=w: hi=mid
        else: lo=mid
    print('first n with W2>=%d: %d'%(w,hi))
# check W2<=min(2W, W(n^2)) on a geometric sweep
bad=0
for k in range(0,1500):
    n=int(1000*1.01**k)
    if not (w2.W2(n)<=min(2*Wn(n),Wn(n*n))): bad+=1
print('violations of W2<=min(2W,W(n^2)) on 1500 pts:',bad)
