import sys, json, multiprocessing as mp, time
import pipeline as P
def w(n):
    t=time.time(); r=P.full_check_n(n); return (n,len(r['fails']),r['fails'][:4],round(time.time()-t,1))
if __name__=='__main__':
    ns=list(range(14,201)); ns.sort(reverse=True)
    with mp.Pool(3) as p, open('full_results.txt','w') as f:
        for r in p.imap_unordered(w,ns): f.write(json.dumps(r)+'\n'); f.flush()
