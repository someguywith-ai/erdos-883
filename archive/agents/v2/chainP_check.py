import re
src=open('/home/user/erdos883/lean/Erdos883/CnPMain.lean').read()
m=re.search(r'theorem mainConjectureUpTo_P800 : MainConjectureUpTo 800 := by\n(.*?)\n  exact (\S+)',src,re.S)
body,ex=m[1],m[2]; exp=601; prev='mainConjectureUpTo_600'; bad=0; used={}
for line in body.split('\n'):
    mm=re.match(r'  have u(\d+) : MainConjectureUpTo (\d+) := (upTo_succ\w*) (\S+) (.*)$',line)
    if not mm: print('UNPARSED',line); bad+=1; continue
    k,k2,kind,p,rest=int(mm[1]),int(mm[2]),mm[3],mm[4],mm[5]
    if k!=k2 or k!=exp or p!=prev: print('CHAIN',line); bad+=1
    if kind=='upTo_succ':
        c=re.match(r'\(([IGP])(\d{4})\.statement (\d+) \(by norm_num\) \(by norm_num\)\)$',rest)
        if not c or int(c[3])!=k: print('CERT',line); bad+=1
        else:
            L=int(c[2]); used.setdefault(c[1]+c[2],[]).append(k)
            if not (L<=k<=L+2): print('RANGE',line); bad+=1
    elif kind=='upTo_succ_nonunit':
        if not ((k%2==0 or k%3==0) and k%6!=0): print('NONUNIT',line); bad+=1
    elif kind=='upTo_succ_prime': pass
    else: print('KIND',line); bad+=1
    prev='u%d'%k; exp=k+1
print('last',exp-1,'exact',ex,'bad',bad)
print(used)
