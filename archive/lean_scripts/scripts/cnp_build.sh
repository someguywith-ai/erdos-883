#!/bin/bash
# Generate and build mode-P certificates one at a time: cnp_build.sh nlo nhi   (agent L10)
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
LOG=${LOG:-/home/user/erdos883/agents/l10/build_log.txt}
export LIM=${LIM:-6000}
for n in $(seq $1 $2); do
  M=$(printf "P%04d" $n)
  isp=1; for ((d=2; d*d<=n; d++)); do if (( n % d == 0 )); then isp=0; break; fi; done
  if (( n % 6 == 0 )); then TOP=1 scripts/cnp_gen $n $n Erdos883/CnPCerts $M > /dev/null
  elif (( n % 2 == 0 || n % 3 == 0 || isp == 1 )); then continue
  else scripts/cnp_gen $n $n Erdos883/CnPCerts $M > /dev/null; fi
  r=$(python3 scripts/cnp_run.py lake build Erdos883.CnPCerts.$M 2>&1 | head -5 | tr '\n' ' ')
  echo "$n $(grep -c '^theorem b' Erdos883/CnPCerts/$M.lean) chunks $r" >> $LOG
done
