#!/bin/bash
# driverx.sh S last : wait for the mode-E chunk to bank S, then mode-P chunks up to `last`
A=/home/user/erdos883/agents/l11
while [ ! -f $A/chunk_1701.done ]; do [ -f $A/STOPX ] && exit 0; grep -q "FAIL\|MEMKILL" $A/build_log.txt && exit 1; sleep 20; done
for hi in $(seq $(( $1 + 100 )) 100 $2); do
  [ -f $A/chunkx_$hi.done ] && continue; [ -f $A/STOPX ] && exit 0
  $A/chunkx.sh $1 $hi || { echo "driverx: chunk $hi FAILED" >> $A/buildx_log.txt; exit 1; }
done
