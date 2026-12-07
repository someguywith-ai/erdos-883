# Test: (a) Shift Lemma as stated; (b) necessity of 'inserted >= s'; (c) deletion never hurts; (d) counting form N(v)<=v equivalence
import random, math
random.seed(1)
def good(l):  # sorted list satisfies l_(i) >= i (1-indexed)
    s=sorted(l); return all(s[i]>=i+1 for i in range(len(s)))
def Ngood(l):  # for all real v: #{<=v} <= v ; check at the list values
    s=sorted(l); 
    for v in s:
        if sum(1 for x in s if x<=v) > v+1e-12: return False
    return True
bad=0; tests=0; nec_fail=0
for trial in range(200000):
    s=random.randint(0,6); n=random.randint(0,12)
    real = random.random()<0.5
    # list with x_(i) >= i+s
    x=[]
    for i in range(1,n+1):
        base=i+s
        x.append(base+ (random.random()*3 if real else random.randint(0,3)))
    random.shuffle(x)
    ins=[ s+(random.random()*4 if real else random.randint(0,4)) for _ in range(s)]
    y=x+ins
    tests+=1
    if not good(y) or not Ngood(y): bad+=1
    # necessity: if one inserted value < s (and s>=1) then the claim can fail for tight x
    if s>=1:
        x2=[i+s for i in range(1,n+1)]
        ins2=[s]*(s-1)+[s-0.5]
        y2=x2+ins2
        if good(y2): nec_fail+=1  # claim would still hold -> not a counterexample; count
    # deletion
    if y:
        k=random.randint(0,len(y)); z=random.sample(y,k)
        if not good(z): bad+=1
print("tests",tests,"violations",bad)
# explicit counterexample for necessity
x=[1+1,2+1,3+1]; y=x+[0.5]   # s=1, inserted 0.5<1
print("necessity counterexample: s=1, x=[2,3,4], insert 0.5 ->", sorted(y), "good?",good(y))
x=[2,3,4]; y=x+[1]; print("insert exactly s=1 ->",sorted(y),"good?",good(y))
# equivalence of sorted form and counting form on random lists
mm=0
for t in range(50000):
    l=[random.choice([random.randint(0,9),random.random()*9]) for _ in range(random.randint(0,9))]
    if good(l)!=Ngood(l): mm+=1
print("sorted-form vs counting-form mismatches",mm)
