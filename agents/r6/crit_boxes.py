# select near-critical boxes from a float screen JSON (explicit margin or bulk margin < thr) -> LIMIT file
import json,sys
d=json.load(open(sys.argv[1])); thr=float(sys.argv[2]); out=sys.argv[3]
s=set()
for key in ('explicit','bulk'):
    for b,r in d[key]:
        if r[0]=='ok' and r[1] and r[1][0][0]<thr: s.add(tuple(b))
json.dump([list(b) for b in s],open(out,'w')); print(len(s),'boxes')
