"""U2(n), |P3|, hypothesis checks for Theorem B' over a range of n."""
import sys, math
def sieve(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return s
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 30000
IS=sieve(NMAX+10)
def U2(n):
    ps=[p for p in range(n//3+1,n//2+1) if IS[p] and 3*p>n]
    good=sum(1 for p in ps if p%15 not in (7,8)); S=set(ps)
    tw=sum(1 for p in ps if p+2 in S); return good-tw, len(ps)
def P3(n): return sum(1 for p in range(n//5+1,n//3+1) if IS[p] and 5*p>n and p>3)
def pow3(n):
    c=0;x=3
    while x<=n: c+=1;x*=3
    return c
if __name__=='__main__':
    first8=None; worstH=None; rows=[]
    for n in range(6,NMAX+1):
        u2,np2=U2(n)
        kB=u2//4; kB2=(u2-3)//2   # transcript's Theorem B range, and Theorem B' range
        if u2>=8 and first8 is None: first8=n
        # H_sigma: |P3|+#powers of 3 >= r+2 for all r<=k-1, k<=kB2  <=> |P3|+pow3 >= kB2+1
        h=P3(n)+pow3(n)-(max(kB2,1)+1)
        if worstH is None or h<worstH[0]: worstH=(h,n)
        if n in (54,100,500,1000,2000,5000,10000,20000,24217,30000): rows.append((n,np2,u2,kB,kB2,P3(n),pow3(n),n//6))
    print("first n with U2>=8 (Theorem B nonvacuous, k>=2):",first8)
    print("min over n in [6,%d] of |P3|+#pow3 - (kB'+1):"%NMAX,worstH)
    print("n |P2| U2 kB=U2//4 kB'=(U2-3)//2 |P3| #pow3 q")
    for r in rows: print(*r)
    # last n with U2<8
    last=max(n for n in range(6,NMAX+1) if U2(n)[0]<8)
    print("last n<=NMAX with U2<8:",last)
