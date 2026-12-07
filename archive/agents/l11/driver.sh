#!/bin/bash
# driver.sh lo hi : run chunks lo..hi in 100-steps, waiting for generated certs (beyond 1900)
A=/home/user/erdos883/agents/l11
for lo in $(seq $1 100 $2); do hi=$((lo+99))
  [ -f $A/chunk_$lo.done ] && continue
  [ -f $A/STOP ] && exit 0
  if [ $lo -gt 1801 ]; then while [ ! -f $A/raw/gen_$lo.done ]; do [ -f $A/STOP ] && exit 0; sleep 30; done; fi
  $A/chunk.sh $lo $hi || { echo "driver: chunk $lo FAILED" >> $A/build_log.txt; exit 1; }
done
