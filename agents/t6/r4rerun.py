import sys,json,random,glob
sys.path.insert(0,'../t3')
import pipeline as P
rec={}
for f in glob.glob('../r4/sweep_*.jsonl'):
    for l in open(f):
        d=json.loads(l); rec[d['n']]=d
random.seed(77)
ns=random.sample([n for n in rec if 3000<=n<=15502],20)
bad=0
for n in sorted(ns):
    r=P.check_n(n,nk=30)
    mism = (len(r['fails'])!=rec[n]['nfail']) or r['nks']!=rec[n]['nk']
    print(n,'nks',r['nks'],'recnk',rec[n]['nk'],'fails',len(r['fails']),'rec',rec[n]['nfail'],'MISMATCH' if mism else 'ok',flush=True)
    bad+=mism
print('mismatches',bad)
