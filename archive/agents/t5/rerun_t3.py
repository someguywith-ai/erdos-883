import sys, json, random
sys.path.insert(0,'/home/user/erdos883/agents/t3')
import multiprocessing as mp
import pipeline as P
rows={}
for l in open('/home/user/erdos883/agents/t3/sample_results.jsonl'):
    r=json.loads(l); rows[r['n']]=r
random.seed(7)
small=[n for n in rows if n<3000]; mid=[n for n in rows if 3000<=n<=20000]; big=[n for n in rows if n>20000]
S=[12,13,14,15,100,355617]+random.sample(small,14)+random.sample(mid,6)+random.sample(big,4)
def work(n):
    r=P.check_n(n,nk=rows[n]['nk']); return n,len(r['fails']),r['fails'][:3]
if __name__=='__main__':
    with mp.Pool(3) as p:
        out=p.map(work,S,chunksize=1)
    bad=0
    for n,nf,f in sorted(out):
        ok = nf==rows[n]['nfail']; bad+= (not ok)
        print(n,nf,rows[n]['nfail'],"OK" if ok else "MISMATCH",f if nf else "")
    print("compared",len(out),"mismatches",bad)
