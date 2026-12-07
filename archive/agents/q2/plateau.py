# Q2: falsification test of P1's Uniform Lemma: natural exact recomputation of the certified gap (G_pv*q, demands)
# at n (u=6/n, e=2^W2(n), THR=(2^max(5,W(n))+2)u, M=400 with per-box fallback) on given boxes, all options exact.
import sys, json
sys.path.insert(0,'/home/user/erdos883/agents/p1')
from fractions import Fraction as F
import p1core as C
RES=16
def boxval(n, box, M=400):
    u=F(6,n); e=2**C.W2(n); thr=2**max(5,C.Wn(n))+2
    out={}
    for m in (M, M//2, M//4):
        ctx=C.Ctx(u,m,THRcoef=thr)
        bE=None; bB=None
        for o in C.options_explicit():
            st=C.build_explicit(ctx,box,*o)
            if st is None: continue
            C.compress(st); s=C.slack_pv(st,u,e,RES)
            if bE is None or s>bE[0]: bE=(s,o)
        for jj in range(13):
            st=C.build_bulk(ctx,box,jj)
            if st is None: continue
            C.compress(st); s=C.slack_pv(st,u,e,RES)
            if bB is None or s>bB[0]: bB=(s,jj)
        if bE is not None and bB is not None:
            q=F(n,6); return (float(bE[0]*q), bE[1], float(bB[0]*q), bB[1], m)
    return None
if __name__=='__main__':
    boxes=[tuple(F(z) for z in b) for b in json.load(open(sys.argv[1]))]
    for n in map(int, sys.argv[2:]):
        for b in boxes:
            r=boxval(n,b)
            print(n, n%6, ','.join(map(str,b)), r, flush=True)
