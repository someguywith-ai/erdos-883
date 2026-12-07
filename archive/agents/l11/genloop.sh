#!/bin/bash
# genloop.sh lo hi : single-process generator, 100-chunks, raw output to agents/l11/raw/<lo>/
cd /home/user/erdos883/lean
A=/home/user/erdos883/agents/l11
for lo in $(seq $1 100 $2); do hi=$((lo+99))
  [ -f $A/raw/gen_$lo.done ] && continue
  [ -f $A/STOPGEN ] && exit 0
  mkdir -p $A/raw/$lo
  s=$(date +%s)
  BCACHE=1 HINT=1 UB=1 LIFT=1 SPLIT=2 nice -n 10 scripts/cn_gen2 $lo $hi $A/raw/$lo > $A/raw/gen_${lo}.txt
  echo "gen $lo-$hi rc=$? $(( $(date +%s)-s ))s $(date)" >> $A/gen_log.txt
  if grep -q FAIL $A/raw/gen_${lo}.txt; then echo "GEN FAIL in $lo-$hi" >> $A/gen_log.txt; exit 1; fi
  touch $A/raw/gen_$lo.done
done
