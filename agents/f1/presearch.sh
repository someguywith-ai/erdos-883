#!/bin/bash
# F1: hint searches (Python, exact) for the other six intervals
cd /home/user/erdos883/agents/f1
for iv in "6545 10000" "10000 16000" "16000 25000" "25000 33648" "33649 50000" "50000 81578"; do set -- $iv
  nice python3 -I minM.py $1 $2 minM_$1_$2.json 1 > minM_$1_$2.log 2>&1
  nice python3 -I stripM.py $1 $2 stripM_$1_$2.json > stripM_$1_$2.log 2>&1
  nice python3 -I smallkM.py $1 $2 > smallkM_$1_$2.log 2>&1
done
echo PRESEARCH DONE
