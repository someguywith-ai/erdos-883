import sys, json, random, time, multiprocessing as mp
import pipeline as P
def work(a):
    n, nk, mode = a
    t=time.time()
    if mode=='full': r=P.full_check_n(n); fails=r['fails']; ws=None
    else:
        r=P.check_n(n,nk=nk); fails=r['fails']
    return dict(n=n,mode=mode,nk=nk,nfail=len(fails),fails=fails[:8],sec=round(time.time()-t,1))
def sample_list():
    random.seed(883); L=[]
    L+= [(n,60,'grid') for n in range(12,3000)]
    n=3000
    while n<=20000: L.append((n,50,'grid')); n+=random.randint(1,7)
    # 20000..NMAX: every 97th is too heavy; use stride ~700 with random jitter, 6 consecutive residues at some
    n=20000
    while n<=355620:
        L.append((n,25,'grid')); n+=random.randint(500,900)
    for b in range(30030,355621,30030):
        for d in range(-3,4):
            if b+d<=355620: L.append((b+d,25,'grid'))
    for c in range(2310,59271,2310): L.append((6*c,25,'grid'))
    for n in (355620,355619,355618,355617,355616,355615,355614): L.append((n,25,'grid'))
    seen=set(); out=[]
    for x in L:
        if x[0] not in seen: seen.add(x[0]); out.append(x)
    return out
if __name__=='__main__':
    L=sample_list(); out=open(sys.argv[1],'w')
    # biggest first for load balance
    L.sort(key=lambda x:-x[0])
    with mp.Pool(3) as pool:
        for res in pool.imap_unordered(work,L,chunksize=1):
            out.write(json.dumps(res)+'\n'); out.flush()
