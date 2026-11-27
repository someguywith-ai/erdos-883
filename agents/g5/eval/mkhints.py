import json,sys
from fractions import Fraction as F
files=['full_81578_M400.json','full_187891_M400.json','full_1113959_M400.json','full_1616615_M400.json','full_tail_7159295_M400.json']
def boxes():
    out=[]
    for ia in range(39):
        for ib in range(20):
            for ic in range(20):
                a=F(ia+1,20);b=F(ib,20);c=F(ic,20)
                if b < min(a+F(1,20),1): out.append((a,b,c))
    return out
B=boxes(); assert len(B)==12180
def fs(x): return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"
for pi,f in enumerate(files):
    d=json.load(open('/home/user/erdos883/agents/p1/out/'+f))['per']
    with open(f'hints_p{pi}.txt','w') as o:
        for i,(a,b,c) in enumerate(B):
            k=f"{fs(a)},{fs(b)},{fs(c)}"
            v=d[k]
            if v[0]!='ok' or not isinstance(v[1],list) or not isinstance(v[1][3],list):
                o.write(f"{i} 0 X 0 0 {v[0]}\n"); continue
            e=v[1]; kind,jj,orr=e[3]; M=e[5]
            o.write(f"{i} {M} {kind} {jj} {orr} {e[0]}\n")
    print(pi, sum(1 for l in open(f'hints_p{pi}.txt') if ' X ' in l))
