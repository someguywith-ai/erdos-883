import sys, math
import numpy as np
from mpmath import iv, mp
from fractions import Fraction
iv.prec = 80
def primes_upto(N):
    s = np.ones(N+1, bool); s[:2]=False
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0].tolist()
X = int(sys.argv[1]) if len(sys.argv)>1 else 2_000_000
PR = primes_upto(X)
def logPi(a, pmin, X=X):
    """rigorous interval enclosure of an UPPER bound for log prod_{pmin<=p}(1+g_a(p)/p).
    primes pmin<=p<=X exactly (interval); p>X: log(1+y)<=y, g_a(p)=(1-t)^-a-1<=a t (1-t)^(-a-1), t=1/p
    (mean value thm), so g/p <= a p^-2 (1-1/X)^-(a+1) (p>X), and sum_{p>X}p^-2 <= sum_{n>X}n^-2 < 1/X."""
    a = iv.mpf(a); s = iv.mpf(0)
    for p in PR:
        if p < pmin: continue
        P = iv.mpf(p)
        g = iv.exp(-a*iv.log(1-1/P)) - 1
        s += iv.log(1+g/P)
    tail = a/iv.mpf(X) * iv.exp(-(a+1)*iv.log(1-1/iv.mpf(X)))
    return s + tail
def ub(a, pmin): return float(logPi(a,pmin).b)   # upper endpoint (log)
def best_alpha(logfun, lo, hi, n=60):
    # float golden/ternary on convex-ish function, only picks alpha; certification is by iv at the chosen alpha
    f=lambda a: logfun(a)
    for _ in range(n):
        m1=lo+(hi-lo)/3; m2=hi-(hi-lo)/3
        if f(m1)<f(m2): hi=m2
        else: lo=m1
    return (lo+hi)/2
def cert_bound(a, pmin, logfactor):
    """returns (upper endpoint of exp(logfactor*... )) as float and Fraction"""
    v = iv.exp(logPi(a,pmin) + logfactor)
    return v.b
