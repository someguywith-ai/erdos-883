#!/bin/bash
# L2: build the Certs2 modules for n in [$1,$2] with $3 parallel lake processes.
# One line per module (wall time, peak RSS) is appended to scripts/cert_build.log.
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
OUT=${CERT_OUT:-/tmp}
for n in $(seq $1 $2); do for m in $(seq 2 $((n/6))); do echo "N${n}C$((2*m+1))"; done; done | \
  xargs -P $3 -I{} sh -c "python3 scripts/cert_mem.py lake build Erdos883.Certs2.{} > $OUT/build_{}.out 2>&1; echo \"{} \$(tail -1 $OUT/build_{}.out)\" >> scripts/cert_build.log"
echo "DONE $1 $2" >> scripts/cert_build.log
