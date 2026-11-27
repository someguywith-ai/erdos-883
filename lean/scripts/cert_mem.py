#!/usr/bin/env python3
"""Run a command, print wall time and peak RSS of children (L2 helper)."""
import resource, subprocess, sys, time
t = time.time(); r = subprocess.run(sys.argv[1:]); dt = time.time() - t
print(f"rc={r.returncode} wall={dt:.1f}s maxrss={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1e6:.2f}GB", file=sys.stderr)
sys.exit(r.returncode)
