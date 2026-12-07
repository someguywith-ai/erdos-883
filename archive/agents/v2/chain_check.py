import re,sys
src=open('/home/user/erdos883/lean/Erdos883/CnMain.lean').read()
def isprime(k): return k>1 and all(k%d for d in range(2,int(k**.5)+1))
thms=re.findall(r'theorem (mainConjectureUpTo_\d+) : MainConjectureUpTo (\d+) := by\n(.*?)\n  exact (\S+)\n',src,re.S)
prevthm=None; expected=54; bad=0; steps=0; kinds={}
for name,N,body,ex in thms:
    N=int(N); prev = None
    for line in body.split('\n'):
        m=re.match(r'  have u(\d+) : MainConjectureUpTo (\d+) := (upTo_succ\w*) (\S+)(.*)$',line)
        if not m: print("UNPARSED",line); bad+=1; continue
        k,k2,kind,src_,rest=int(m[1]),int(m[2]),m[3],m[4],m[5]
        steps+=1
        if k!=k2 or k!=expected: print("GAP/MISMATCH",line); bad+=1
        want = ('u%d'%(k-1)) if prev is not None else (prevthm or 'mainConjectureUpTo_53')
        if src_!=want: print("PREV MISMATCH",line,want); bad+=1
        # expected kind
        if k%6==0: ek='upTo_succ_top'
        elif k%2==0 or k%3==0: ek='upTo_succ_nonunit'
        elif isprime(k) and k>500: ek='upTo_succ_prime'
        else: ek='upTo_succ'
        if k<=500: ek='upTo_succ'
        if kind!=ek: print("KIND",k,kind,ek); bad+=1
        if kind in('upTo_succ','upTo_succ_top'):
            cm=re.search(r'N(\d{4})\.(statement|top)',rest)
            if not cm or int(cm[1])!=k or (cm[2]=='top')!=(kind=='upTo_succ_top'): print("CERT",line); bad+=1
        kinds[kind]=kinds.get(kind,0)+1
        prev=k; expected=k+1
    if ex!='u%d'%N or prev!=N: print("END",name,ex,N); bad+=1
    prevthm=name
print("theorems",[t[0] for t in thms]); print("steps",steps,"last",expected-1,"kinds",kinds,"bad",bad)
