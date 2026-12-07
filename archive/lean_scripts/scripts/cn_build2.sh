#!/bin/bash
# Build certificate modules one at a time: cn_build2.sh nlo nhi [dir-module-prefix]
# Waits while /home/user/erdos883/agents/l8/PAUSE exists (checked before each module).
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
LOG=${LOG:-/home/user/erdos883/agents/l8/build_log.txt}
DIR=${3:-CnCerts}
for n in $(seq $1 $2); do
  M=$(printf "N%04d" $n)
  [ -f Erdos883/$DIR/$M.lean ] || continue
  while [ -f /home/user/erdos883/agents/l8/PAUSE ]; do sleep 5; done
  s=$(date +%s)
  if nice -n 10 lake build Erdos883.$DIR.$M > /home/user/erdos883/agents/l8/out/build_${DIR}_$M.out 2>&1; then
    echo "$DIR $n OK $(( $(date +%s) - s ))s" >> $LOG
  else
    echo "$DIR $n FAIL $(( $(date +%s) - s ))s" >> $LOG; tail -20 /home/user/erdos883/agents/l8/out/build_${DIR}_$M.out >> $LOG
  fi
done
