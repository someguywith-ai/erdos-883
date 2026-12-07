import sys, ast, collections
ref={}; rows=[]
for f in sys.argv[1:]:
    for l in open(f):
        p=l.split(None,6)
        if len(p)<7: continue
        pi,n,mod,w2,w,box=p[0],int(p[1]),int(p[2]),p[3],p[4],p[5]; r=ast.literal_eval(p[6])
        rows.append((pi,n,mod,box,r))
first={}
for pi,n,mod,box,r in rows:
    if (pi,box) not in first or n<first[(pi,box)][0]: first[(pi,box)]=(n,r)
viol=0; cnt=collections.Counter(); mins={}
for pi,n,mod,box,r in rows:
    n0,r0=first[(pi,box)]
    if r is None or r0 is None: print('NONE',pi,n,box); viol+=1; continue
    cnt[pi]+=1
    for idx,name in ((0,'E'),(2,'B')):
        if r[idx] < r0[idx]-1e-9: viol+=1; print('DECREASE',pi,n,mod,box,name,r0[idx],'->',r[idx])
    g=min(r[0],r[2]); 
    if pi not in mins or g<mins[pi][0]: mins[pi]=(g,n,box)
ns=collections.defaultdict(set)
for pi,n,mod,box,r in rows: ns[pi].add(n)
for pi in sorted(ns): print('plateau',pi,'n tested',len(ns[pi]),'evals',cnt[pi],'first n',min(ns[pi]),'min gap over tests',mins.get(pi))
print('decreases vs first-n gap (per box, per model):',viol)
