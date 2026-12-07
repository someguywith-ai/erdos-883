#!/bin/bash
# Resume of the P4 mode-P runs from the last completed n (results per n are independent of the start point).
cd /home/user/erdos883/agents/p4
( s=$(date +%s); TMW=64 nice -n 10 ./crit_fixed P 45833 108000 0 1000 >> out/P_3001_108000.txt; echo "segment2 P [45833,108000] wall=$(( $(date +%s)-s ))s" >> out/times.txt ) &
( s=$(date +%s); TMW=64 nice -n 10 ./crit_fixed P 112448 140316 0 1000 >> out/P_108001_140316.txt; echo "segment2 P [112448,140316] wall=$(( $(date +%s)-s ))s" >> out/times.txt ) &
wait
echo ALLDONE >> out/times.txt
