#!/bin/bash
# cn_auto.sh first_lo last_hi : pipelined chunks of 100 (generation of the next chunk overlaps the
# Lean build of the current one). Markers in agents/l8/out/. Checkpoints: every 100 from 500.
cd /home/user/erdos883/lean
O=/home/user/erdos883/agents/l8/out
lo0=$1; hi0=$2
( for lo in $(seq $lo0 100 $hi0); do hi=$((lo+99));
    [ -f $O/gen_$lo.done ] && continue
    while [ -f /home/user/erdos883/agents/l8/STOP ]; do sleep 30; done
    scripts/cn_gen2.sh $lo $hi && touch $O/gen_$lo.done || { echo "gen $lo FAIL" >> /home/user/erdos883/agents/l8/build_log.txt; exit 1; }
  done ) &
for lo in $(seq $lo0 100 $hi0); do hi=$((lo+99))
  while [ ! -f $O/gen_$lo.done ]; do sleep 10; done
  [ -f /home/user/erdos883/agents/l8/STOP ] && { echo "STOP before $lo" >> /home/user/erdos883/agents/l8/build_log.txt; exit 0; }
  while pgrep -x -f "/bin/bash scripts/cn_chunk.sh 801 900 900 500 600 700 800 900" > /dev/null; do sleep 10; done
  cps=$(seq 500 100 $hi | tr '\n' ' ')
  scripts/cn_chunk2.sh $lo $hi $hi $cps
  grep -q "CnMain $hi OK" /home/user/erdos883/agents/l8/build_log.txt || { echo "auto stop: CnMain $hi not OK" >> /home/user/erdos883/agents/l8/build_log.txt; exit 1; }
done
