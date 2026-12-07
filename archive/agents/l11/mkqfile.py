#!/usr/bin/env python3
"""mkqfile.py H out : QU/QT tables of the mode-P base [1,H] in cn4_gen's QFILE format (mirrors cn4_gen.c setup)."""
import sys
H=int(sys.argv[1])
def isprime(p):
    if p<2: return False
    e=2
    while e*e<=p:
        if p%e==0: return False
        e+=1
    return True
def rho(x):
    y=x
    while y%2==0: y//=2
    while y%3==0: y//=3
    a=b=1; d=5
    while True:
        if y<=1: break
        if y<d*d:
            if isprime(y) and y>=5: a*=y-1; b*=y
            else: a=0; b=1
            break
        if y%d==0:
            if isprime(d):
                a*=d-1; b*=d
                while y%d==0: y//=d
            else: a=0; b=1; break
        d+=2
    return a,b
qx={}
for x in range(1,H+1):
    a,b=rho(x); qx[x]=(a<<32)//b
U=sorted([x for x in range(1,H+1) if x%6 in (1,5)], key=lambda x:(qx[x],x))
T=sorted([x for x in range(1,H+1) if x%6==3], key=lambda x:(qx[x],x))
def suf(L):
    Q=[0]*len(L)
    for a in range(len(L)-1,-1,-1):
        v=qx[L[a]]; Q[a]= v if (a==len(L)-1 or v<Q[a+1]) else Q[a+1]
    return Q
QU,QT=suf(U),suf(T)
with open(sys.argv[2],"w") as f:
    f.write("QU %d\n%s\nQT %d\n%s\n"%(len(QU)," ".join(map(str,QU)),len(QT)," ".join(map(str,QT))))
print(len(QU),len(QT))
