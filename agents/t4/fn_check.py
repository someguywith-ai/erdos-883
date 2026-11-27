"""Is f(n) (max |A| with G(A) bipartite, coprime graph) equal to floor(n/2)+floor(n/3)-floor(n/6) (=|multiples of 2 or 3|)?
ILP: A = X u Y disjoint, X and Y pairwise non-coprime (note 1 can't be in a set of size>=2; singleton ok)."""
import numpy as np, math
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
for n in list(range(3,61,1)):
    N=n; nv=2*N; rows=[]
    pairs=[(a,b) for a in range(1,N+1) for b in range(a+1,N+1) if math.gcd(a,b)==1]
    M=lil_matrix((2*len(pairs)+N,nv))
    r=0
    for a,b in pairs:
        for off in (0,N): M[r,a-1+off]=1; M[r,b-1+off]=1; r+=1
    for i in range(N): M[r,i]=1; M[r,N+i]=1; r+=1
    res=milp(-np.ones(nv),constraints=LinearConstraint(M.tocsr(),-np.inf,1),integrality=np.ones(nv),bounds=Bounds(0,1))
    opt=round(-res.fun); T=n//2+n//3-n//6
    if opt!=T: print("n",n,"max bipartite",opt,"T(n)",T,"DIFF")
print("done")
