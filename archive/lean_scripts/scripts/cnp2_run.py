#!/usr/bin/env python3
"""L13: run a command under nice -n 10 with an RSS cap (whole process tree).
usage: cnp2_run.py LIMIT_MB cmd...   -> prints rc, wall time, peak RSS (MB); kills tree above LIMIT_MB."""
import sys, subprocess, time, os, signal
lim = float(sys.argv[1]); cmd = sys.argv[2:]
def tree_rss(pid):
    tot = 0; stack = [pid]; seen = set()
    while stack:
        p = stack.pop()
        if p in seen: continue
        seen.add(p)
        try:
            with open('/proc/%d/statm' % p) as f: tot += int(f.read().split()[1]) * 4096
            for t in os.listdir('/proc/%d/task' % p):
                with open('/proc/%d/task/%s/children' % (p, t)) as f:
                    stack += [int(c) for c in f.read().split()]
        except Exception: pass
    return tot / 2**20
t = time.time()
pr = subprocess.Popen(["nice", "-n", "10"] + cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
peak = 0; killed = False
import threading
out = []
th = threading.Thread(target=lambda: out.append(pr.stdout.read())); th.start()
while pr.poll() is None:
    r = tree_rss(pr.pid); peak = max(peak, r)
    if os.environ.get('TL') and int((time.time()-t)*10) % 20 == 0: sys.stderr.write("t=%.0f rss=%.0f\n" % (time.time()-t, r))
    if r > lim:
        killed = True
        os.killpg(pr.pid, signal.SIGKILL)
        break
    time.sleep(0.1)
pr.wait(); th.join()
dt = time.time() - t
txt = (out[0] if out else b'').decode(errors='replace')
import resource
ru = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
print("rc=%d time=%.1fs peakRSS=%.0fMB maxrss(children)=%.0fMB%s" % (pr.returncode, dt, peak, ru, " KILLED(limit)" if killed else ""))
lines = txt.splitlines()
print("\n".join(lines[:60]))
sys.exit(1 if killed else pr.returncode)
