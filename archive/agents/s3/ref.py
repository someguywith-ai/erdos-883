import sys; sys.path.insert(0,'/home/user/erdos883/agents/t3')
import pipeline as P
nk=int(sys.argv[1]); wm=int(sys.argv[2])
for n in map(int,sys.argv[3:]):
    ctx=P.Ctx(n); u2=P.U2(n); kmin=max(2,u2//4+1); ks=P.k_grid(ctx,kmin,nk)
    nfail=0; sm=10**9; arg=None; fl=[]
    for k in ks:
        for r in P.r_grid(ctx,k):
            dc={}
            def dres(tp,jj):
                key=(tp,min(jj,3))
                if key not in dc: dc[key]=P.defect_ok(ctx,k,r,tp,jj)
                return dc[key]
            for m in P.m_grid(ctx):
                good=False; why=0; bs=None
                for j in P.j_cands(ctx,k,r,m):
                    t=m+1-j
                    if dres(t>=1,j) is None: why=1; continue
                    res=P.lemmaG_ok(ctx,k,r,m,j,True,ret=True)
                    if res is not None and res[0]: good=True; bs=res[1]+3; break
                    why=2
                if good:
                    if bs<sm: sm=bs; arg=(k,r,m)
                else:
                    nfail+=1
                    if len(fl)<3: fl.append((k,r,m,why))
    out="%d %d %d %d %d %s %s"%(n,ctx.q,len(ks),nfail,sm if sm<10**8 else 1<<50,"%d,%d,%d"%arg,"".join("(%d,%d,%d,%d)"%x for x in fl) or "-")
    if wm and n%wm==0:
        w=P.worst_margin(n,nk=nk); out+=" WM %d %d,%d,%d"%(w[0]+3,*w[1])
    print(out,flush=True)
