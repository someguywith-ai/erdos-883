"""Run T3's pipeline (unchanged copy) with Theorem B switched off (kmin=2): does the pipeline alone cover 2<=k<=U2/4?"""
import sys, t3_pipeline_copy as P
realU2=P.U2
for n in map(int,sys.argv[1:]):
    u2=realU2(n); P.U2=lambda n:0
    ctx=P.Ctx(n); ks=list(range(2,u2//4+1))
    fails=[]
    for k in ks:
        for r in range(0,min(k-1,ctx.nT)+1):
            for m in P.m_grid(ctx):
                ok=False
                for j in P.j_cands(ctx,k,r,m):
                    t=m+1-j
                    if P.defect_ok(ctx,k,r,t>=1,j) is None: continue
                    if P.lemmaG_ok(ctx,k,r,m,j): ok=True;break
                if not ok: fails.append((k,r,m))
    P.U2=realU2
    print(n,'U2',u2,'k range 2..',u2//4,'all r, m-grid: fails',len(fails),fails[:5],flush=True)
