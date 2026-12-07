from fractions import Fraction as F
def W(n):
    pr=1;w=0
    for p in (5,7,11,13,17,19,23,29,31):
        if pr*p<=n: pr*=p;w+=1
        else: break
    return w
C=799
def n0(m,tail,const):
    n=100000
    while not ((m-tail)*F(n,6) > F(10,3)*C+4**W(n)+const): n+=1
    return n
m1=F(624,10000); m2=F(3557,57000)
for tail in (F(35,10**6),24*F(14513,10**10)):
    for const in (9,20,50):
        print("tail=%.4e const=%d  n0(m=0.0624)=%d  n0(m=3557/57000)=%d"%(float(tail),const,n0(m1,tail,const),n0(m2,tail,const)))
print("sensitivity to tail budget (const=9):")
c=12*F(14513,10**10)
for mult in (2,3,4,6):
    t=mult*c
    print(" budget %d c = %.4e q : n0(m=0.0624)=%d, n0(exact m)=%d"%(mult,float(t),n0(m1,t,9),n0(m2,t,9)))
