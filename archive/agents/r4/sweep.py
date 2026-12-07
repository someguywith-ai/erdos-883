import sys,json,time
import pipeline as P
lo,hi,w,W,nk,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),sys.argv[6]
with open(out,'a') as f:
    for n in range(lo+w,hi+1,W):
        t=time.time(); r=P.check_n(n,nk=nk)
        f.write(json.dumps(dict(n=n,nk=r['nks'],nfail=len(r['fails']),fails=r['fails'][:5],sec=round(time.time()-t,2)))+'\n'); f.flush()
