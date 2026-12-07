import sys,glob,collections
rows={}
for f in glob.glob('out/full_*.txt')+glob.glob('out/ph_*.txt'):
    for l in open(f):
        p=l.split()
        if len(p)<7: continue
        n=int(p[0]); q=int(p[1]); rows[n]=(q,int(p[2]),int(p[3]),int(p[4]),p[5],p[6]," ".join(p[7:]))
ns=sorted(rows)
print("n evaluated:",len(ns),"min",ns[0],"max",ns[-1])
exp=set(range(15503,ns[-1]+1)); miss=sorted(exp-set(ns)); print("missing in [15503,max]:",len(miss),miss[:10])
c=15503
while c in rows: c+=1
print("contiguous exhaustive range [15503,%d]"%(c-1))
print("coverage of [15503,140316]: %d / %d = %.4f"%(sum(1 for n in ns if n<=140316),140316-15503+1,sum(1 for n in ns if n<=140316)/(140316-15503+1)))
mx=0;prev=15502
for n in ns:
    if n<=140316: mx=max(mx,n-prev); prev=n
print("max gap between evaluated n:",mx)
fails=[n for n in ns if rows[n][2]>0]; print("n with failures:",len(fails),fails[:20])
rat=sorted((rows[n][3]/rows[n][0],n) for n in ns)
print("lowest 15 slack/q:",[(round(a,4),n,rows[n][3]) for a,n in rat[:15]])
print("slack/q range overall",rat[0][0],rat[-1][0])
bins=[15503,20000,30000,50000,80000,110000,140317]
for a,b in zip(bins,bins[1:]):
    r=[(rows[n][3]/rows[n][0],n) for n in ns if a<=n<b]
    if r: print("range [%d,%d): n=%d min slack/q=%.4f (n=%d) max=%.4f mean=%.4f; min abs slack %d"%(a,b,len(r),min(r)[0],min(r)[1],max(r)[0],sum(x for x,_ in r)/len(r),min(rows[n][3] for n in ns if a<=n<b)))
nks=collections.Counter(rows[n][1] for n in ns); print("nks dist",sorted(nks.items()))
argk=collections.Counter(rows[n][4].split(',')[1] for n in ns); print("argmin r dist",argk.most_common(3))
mm=collections.Counter(rows[n][4].split(',')[2]==str(rows[n][0]) for n in ns); print("argmin m==q:",mm)
# Lipschitz in n
d=[(abs(rows[n+1][3]-rows[n][3]),n) for n in ns if n+1 in rows]; print("max |slack(n+1)-slack(n)|:",max(d), "mean",sum(x for x,_ in d)/len(d))
dq=[(abs(rows[n+1][3]/rows[n+1][0]-rows[n][3]/rows[n][0]),n) for n in ns if n+1 in rows]; print("max |d slack/q| per step:",max(dq))
# slope: slack(n) vs n rolling: per-1 step increase min
dd=[(rows[n+1][3]-rows[n][3],n) for n in ns if n+1 in rows]; print("min signed step",min(dd),"max",max(dd))
w=[l for f in glob.glob('out/full_*.txt')+glob.glob('out/ph_*.txt') for l in open(f) if ' WM ' in l]
print("WM samples:",len(w))
ratio=[]
for l in w:
    p=l.split(); n=int(p[0]); wm=int(p[p.index('WM')+1]); ratio.append((wm/int(p[1]),n,wm,rows[n][3]))
print("WM min slack/q",min(ratio) if ratio else None)
print("WM >= pipe slack for all:",all(x[2]>=x[3] for x in ratio))
