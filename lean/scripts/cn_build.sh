#!/bin/bash
# Build the C(n) certificate modules one at a time: cn_build.sh nlo nhi
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
LOG=${LOG:-/home/user/erdos883/agents/l8/build_log.txt}
for n in $(seq $1 $2); do
  M=$(printf "N%04d" $n)
  [ -f Erdos883/CnCerts/$M.lean ] || continue
  s=$(date +%s)
  if nice -n 10 lake build Erdos883.CnCerts.$M > /home/user/erdos883/agents/l8/out/cn_build_$M.out 2>&1; then
    echo "$n OK $(( $(date +%s) - s ))s" >> $LOG
  else
    echo "$n FAIL $(( $(date +%s) - s ))s" >> $LOG; tail -20 /home/user/erdos883/agents/l8/out/cn_build_$M.out >> $LOG
  fi
done
