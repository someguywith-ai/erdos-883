# S2 item 1 test: real integer interleave of N elements (each valued at its cell's lower-end quantile, the WORST allowed value)
# versus the M-cell model.  Checks  max_v [ #real{LB<=v} - model_count(v) ] <= N/M + RUNS(v) + 1  (idealised window, no forced ends)
import sys, random
sys.argv=['x','float','84590','533','799','6.1e-6']
import cert_atoms_base as B, numpy as np
M=200; q=84590/6
random.seed(5)
def idealised(N,a,pop):
    V,C=(B.UV,B.UC) if pop=='U' else (B.TV,B.TC)
    # cell values: v_c=Q(a+(c-1)*N/(M q)),  real element i (1..N) value v_{ceil(iM/N)}
    cv=[float(V[min(np.searchsorted(C,a+(c)*N/(M*q),side='left'),len(V)-1)]) for c in range(M)]
    y=[cv[min(M-1,-(-i*M//N)-1)] for i in range(1,N+1)]
    seq=[0]*N; seq[0::2]=y[::-1][:(N+1)//2]; seq[1::2]=y[:N//2]
    real=[seq[i]*seq[i+1] for i in range(N-1)]
    mod_seq=B.iseq(cv); mp=[mod_seq[i]*mod_seq[i+1] for i in range(M-1)]
    return real,mp,cv
worst=-1e9; worstrel=-1e9
for trial in range(300):
    N=random.randint(2000,9000); a=random.uniform(0,1.5); pop=random.choice('UT')
    if pop=='T': a=random.uniform(0,0.5)
    real,mp,cv=idealised(N,a,pop)
    # LB = identity map on product (monotone); thresholds over product values
    rs=np.array(sorted(real)); w=N/M
    A=mp[0::2]; Bc=mp[1::2]
    def runs(ch,v):
        r=0;prev=False
        for x in ch:
            inn=x<=v
            if inn and not prev: r+=1
            prev=inn
        return r
    mx=-1e9
    for v in set(mp):
        rc=int(np.searchsorted(rs,v,side='right'))
        mc=w*sum(1 for x in mp if x<=v)
        extra=rc-mc
        bound=w+runs(A,v)+runs(Bc,v)+1
        mx=max(mx,extra-bound)
        worst=max(worst,extra)
    worstrel=max(worstrel,mx)
print('max over trials of (real - model - [N/M+runs+1]) =',worstrel,' (<=0 means claim holds); max raw excess',worst)
