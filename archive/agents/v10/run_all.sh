#!/bin/bash
cd /home/user/erdos883/agents/v10
nice -n 19 timeout 2400 python3 adversarial2.py 36 100 300 400 > adv2_36_100.txt 2>&1
for n in $(seq 6 70); do
  s=$(date +%s)
  nice -n 19 timeout 2400 ./exh $n 0 >> exh_main.txt 2>&1 || { echo "n=$n timed out/failed" >> exh_main.txt; break; }
  echo "  time $(( $(date +%s) - s ))s" >> exh_main.txt
done
