#!/bin/bash
# P4 production re-run of C(n) with the Lemma-D pad fix. Same settings as P2 (TMW=64, defaults otherwise). 2 processes, nice 10.
cd /home/user/erdos883/agents/p4
( s=$(date +%s); TMW=64 nice -n 10 ./crit_fixed E 6 3000 0 1000 > out/E_6_3000.txt; echo "E_6_3000 wall=$(( $(date +%s)-s ))s" >> out/times.txt
  s=$(date +%s); TMW=64 nice -n 10 ./crit_fixed P 3001 108000 0 1000 > out/P_3001_108000.txt; echo "P_3001_108000 wall=$(( $(date +%s)-s ))s" >> out/times.txt ) &
( s=$(date +%s); TMW=64 nice -n 10 ./crit_fixed P 108001 140316 0 1000 > out/P_108001_140316.txt; echo "P_108001_140316 wall=$(( $(date +%s)-s ))s" >> out/times.txt ) &
wait
echo ALLDONE >> out/times.txt
