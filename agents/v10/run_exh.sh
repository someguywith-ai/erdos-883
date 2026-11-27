#!/bin/bash
cd /home/user/erdos883/agents/v10
for n in $(seq 6 60); do
  s=$(date +%s)
  nice -n 19 timeout 3600 ./exh $n 0 >> exh_main.txt 2>&1 || { echo "n=$n timed out/failed" >> exh_main.txt; break; }
  echo "  time $(( $(date +%s) - s ))s" >> exh_main.txt
done
