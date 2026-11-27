#!/usr/bin/env python3
# usage: tv.py cmd args... ; wall time, max RSS of children (rusage) and peak RssAnon of any
# descendant process (polled every 0.2 s) -- replacement for /usr/bin/time -v (absent here).
import sys,subprocess,resource,time,os
def desc(pid):
    out=[];st=[pid]
    while st:
        p=st.pop()
        try:
            for t in os.listdir(f'/proc/{p}/task'):
                for c in open(f'/proc/{p}/task/{t}/children').read().split(): out.append(int(c)); st.append(int(c))
        except Exception: pass
    return out
t=time.time(); pr=subprocess.Popen(sys.argv[1:]); peak=0; peakname=''
while pr.poll() is None:
    for p in [pr.pid]+desc(pr.pid):
        try:
            d=dict(l.split(':',1) for l in open(f'/proc/{p}/status'))
            a=int(d.get('RssAnon','0 kB').split()[0])
            if a>peak: peak=a; peakname=d['Name'].strip()
        except Exception: pass
    time.sleep(0.2)
ru=resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"[tv] rc={pr.returncode} wall={time.time()-t:.1f}s user={ru.ru_utime:.1f}s maxrss={ru.ru_maxrss/1024:.0f}MB peakAnon={peak/1024:.0f}MB({peakname})",file=sys.stderr)
sys.exit(pr.returncode)
