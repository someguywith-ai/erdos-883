#!/bin/bash
# Mode-P interval certificates [6k-1, 6k+1], one at a time: cnp_build_iv.sh klo khi   (agent L10)
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
LOG=${LOG:-/home/user/erdos883/agents/l10/build_log.txt}
export LIM=${LIM:-6000}
[ -n "$GRP" ] && export GRP
for k in $(seq $1 $2); do
  a=$((6*k-1)); b=$((6*k+1)); M=$(printf "${PFX:-I}%04d" $a)
  g=$(scripts/cnp_gen $a $b Erdos883/CnPCerts $M | tail -1)
  r=$(python3 scripts/cnp_run.py lake build Erdos883.CnPCerts.$M 2>&1 | head -5 | tr '\n' ' ')
  echo "$a-$b $(grep -c '^theorem b' Erdos883/CnPCerts/$M.lean) chunks; $g; $r" >> $LOG
done
