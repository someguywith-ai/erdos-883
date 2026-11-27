from fractions import Fraction as F
exec(open('n0.py').read().split("m=F(3557")[0])
C=799
def ok(n,m,C=C,eps=F(35,10**6)):
    return (m-eps)*F(n,6) > F(10,3)*C+4**W(n)+9
for m,lab in [(F(3557,57000),"P0=31 exact margin"),(F(624,10000),"0.0624 rounded")]:
    n=300000
    while not ok(n,m): n+=1
    print(lab,"n0=",n, "W=",W(n))
    # confirm n-1 fails and check monotone beyond (W steps at 85085,1616615)
    print(" n0-1 ok?",ok(n-1,m)," ok at n0+1e5, 1e6, 1.6e6, 1.7e6, 1e8?",[ok(x,m) for x in (n+10**5,10**6,1616615,1700000,10**8)])
# honest alternatives
for label,rhs in [("(2/3)C+C (=5/3 C)",lambda w:F(5,3)*C+4**w+9),("10/3C, W with primes>=5 but 2^{omega(ab)}<=2^{2W}",lambda w:F(10,3)*C+4**w+9)]:
    pass
print("W(n)=6 starts at", 5*7*11*13*17*19, " W=7 at",5*7*11*13*17*19*23)
# large n: need margin*q > 10/3 C + 4^W: W~ pi... check no violation up to 3.7e7 (W=6 between 1616615 and 37182145)
n=1616615; m=F(3557,57000); print("at 1616615:",float((m-F(35,10**6))*n/6), 10/3*C+4**6+9, ok(n,m))
n=37182145; print("at 37182145 (W=7):",float((m-F(35,10**6))*n/6), 10/3*C+4**7+9, ok(n,m))
