import math, itertools
# independent brute: max |A| in [1..n] s.t. A splits into two pairwise-non-coprime sets (n<=26) via max over bipartitions DFS
def best(n):
    nc=[[math.gcd(a,b)>1 for b in range(n+1)] for a in range(n+1)]
    # cliques of the non-coprime graph (1 excluded except singleton); need max X+Y disjoint cliques
    import sys
    nodes=list(range(2,n+1))
    cl=[]
    def ext(c,cand):
        cl.append(tuple(c))
        for i,v in enumerate(cand):
            ext(c+[v],[w for w in cand[i+1:] if nc[v][w]])
    ext([],nodes)
    cl.sort(key=len,reverse=True)
    b=1
    for i,x in enumerate(cl):
        if 2*len(x)<=b: break
        sx=set(x)
        for y in cl[i:]:
            if len(x)+len(y)<=b: break
            if not sx&set(y): b=len(x)+len(y); break
    return b
for n in range(3,23):
    print(n,best(n),n//2+n//3-n//6)
