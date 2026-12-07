#!/usr/bin/env python3
# Q1: EXHAUSTIVE real-A test of the C(n) strategy for small n: every A with |A|=f(n)+1, every m<=n/6,
# option = crit's BOXD-assigned option and my first pointwise option; checks forced vertex, positionwise model domination, SDR, cycle.
import sys, itertools
sys.argv=[sys.argv[0]]+sys.argv[1:]
import importlib.util
spec=importlib.util.spec_from_file_location("q1r","/home/user/erdos883/agents/q1/q1real_lib.py"); q=importlib.util.module_from_spec(spec); spec.loader.exec_module(q)
from math import gcd
nlo,nhi=int(sys.argv[1]),int(sys.argv[2])
for n in range(nlo,nhi+1):
    M=q.Model(n); bx=q.boxes_for(n); tot=dict(A=0,inst=0,viol=0)
    NU=[x for x in range(1,n+1) if x%6 not in (1,5)]
    for k in range(1,M.N+1):
        for UA in itertools.combinations(M.U,k):
            for dl in itertools.combinations(NU,k-1):
                ds=set(dl); TA=[x for x in M.T if x not in ds]; EA=[x for x in M.E if x not in ds]; SA=[x for x in M.S if x not in ds]
                r=M.NT-len(TA); D=k-1-r; A=set(UA)|set(TA)|set(EA)|set(SA); tot['A']+=1
                for m in range(1,M.q+1):
                    for o in {q.claimed(bx,D,r,m), M.firstopt(D,r,m)}:
                        if o is None: tot['viol']+=1; print("NO OPTION",n,D,r,m); continue
                        sh,j,t=o; tot['inst']+=1
                        z=M.lam(sh,j,t,D,r,m)
                        res,err=q.run_strategy(M,list(UA),TA,EA,SA,sh,j,t,m)
                        if z is None or res is None: tot['viol']+=1; print("FORCED",n,D,r,m,o,err); continue
                        lam,thr=z; us,b,c,dem,sets,forced,fv=res
                        bad = forced<thr or any(len(sets[i])<lam[i] for i in range(m))
                        mt=q.match(sets)
                        if mt is None: bad=True
                        else:
                            cyc=q.assemble(sh,us,b,c,mt,fv,j,t)
                            ok=len(cyc)==2*m+1 and len(set(cyc))==len(cyc) and all(x in A for x in cyc) and all(gcd(cyc[i],cyc[(i+1)%len(cyc)])==1 for i in range(len(cyc)))
                            bad = bad or not ok
                        if bad: tot['viol']+=1; print("VIOL",n,UA,dl,m,o)
    print(n,tot,flush=True)
