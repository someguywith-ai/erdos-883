import time,sys
t=time.time()
import pipeline as P
print('import',time.time()-t)
for n in (3000,5000,20000):
    t=time.time(); r=P.check_n(n,nk=25); print(n,len(r['fails']),r['nks'],time.time()-t)
    t=time.time(); print(P.worst_margin(n,nk=25),time.time()-t, n//6)
