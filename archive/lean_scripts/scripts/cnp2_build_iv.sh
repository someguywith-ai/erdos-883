#!/bin/bash
# L13: kernel-check an interval certificate (parts, then the join): cnp2_build_iv.sh G02999
# one lean process at a time (nice 10, RSS cap 2900 MB); log to agents/l13/iv_log.txt
cd /home/user/erdos883/lean
M=$1; LOG=/home/user/erdos883/agents/l13/iv_log.txt
T0=$(date +%s)
for f in $(ls Erdos883/CnP2Certs/${M}P*.lean | sort -V) Erdos883/CnP2Certs/$M.lean; do
  r=$(scripts/cnp2_mk.sh $f 2900 | head -3 | tr '\n' ' ')
  echo "$(basename $f) boxdecls=$(grep -c '^theorem b' $f) $r" >> $LOG
  case "$r" in rc=0*) ;; *) echo "FAILED $f" >> $LOG; exit 1;; esac
done
echo "$M total wall $(( $(date +%s) - T0 ))s" >> $LOG
