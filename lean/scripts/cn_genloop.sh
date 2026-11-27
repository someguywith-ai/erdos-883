#!/bin/bash
# cn_genloop.sh lo hi : generate chunks of 100 ahead of the builder (markers in agents/l8/out/).
cd /home/user/erdos883/lean
O=/home/user/erdos883/agents/l8/out
for lo in $(seq $1 100 $2); do hi=$((lo+99))
  [ -f $O/gen_$lo.done ] && continue
  while [ -f /home/user/erdos883/agents/l8/STOP ]; do sleep 30; done
  scripts/cn_gen2.sh $lo $hi && touch $O/gen_$lo.done || { echo "gen $lo FAIL" >> /home/user/erdos883/agents/l8/build_log.txt; exit 1; }
done
