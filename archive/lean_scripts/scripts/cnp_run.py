#!/usr/bin/env python3
"""Run a command under nice, report wall time and peak RSS of children: cnp_run.py cmd..."""
import sys, subprocess, time, resource
t = time.time()
r = subprocess.run(["nice", "-n", "10"] + sys.argv[1:], capture_output=True, text=True)
dt = time.time() - t
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
out = [l for l in (r.stdout + r.stderr).splitlines() if "error" in l.lower()]
print("rc=%d time=%.1fs peakRSS=%.0fMB" % (r.returncode, dt, rss))
for l in out[:20]: print(l)
sys.exit(r.returncode)
