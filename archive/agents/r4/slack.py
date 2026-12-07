import sys,json
import pipeline as P
ns=eval(sys.argv[1]); out=sys.argv[2]; nk=int(sys.argv[3])
with open(out,'a') as f:
    for n in ns:
        s,arg=P.worst_margin(n,nk=nk)
        f.write(json.dumps(dict(n=n,q=n//6,slack=s+3,arg=arg))+'\n'); f.flush()
