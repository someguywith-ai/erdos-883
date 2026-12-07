#!/bin/bash
# F1: generate + kernel-check the certificates of the six remaining mid intervals, one Lean process at a time.
# Waits for drive2_I04801.sh to finish. Log: build_log.txt.  (~5-6 CPU-h per interval)
cd /home/user/erdos883/agents/f1
while pgrep -f drive2_I04801.sh >/dev/null; do sleep 60; done
for iv in "6545 10000 128" "10000 16000 128" "16000 25000 128" "25000 33648 128" "33649 50000 256" "50000 81578 256"; do
  set -- $iv; T=$(printf "I%05d" $1)
  case $1 in 6545|10000) [ -f minM2_$1_$2.json ] || nice python3 -I minM.py $1 $2 minM2_$1_$2.json 1 2 > minM2_$1_$2.log 2>&1; B=minM2_$1_$2.json;; *) B=minM_$1_$2.json;; esac
  K=$(cat smallkM_$1_$2.log)
  python3 gen_mid.py $1 $2 $3 4 --boxes $B --strip stripM_$1_$2.json --kM $K || { echo "GEN FAILED $T" >> build_log.txt; continue; }
  ./mkmid.sh Erdos883.MidCerts.$T 2500 || { echo "FAILED $T model" >> build_log.txt; continue; }
  for m in $(seq -f "%02g" 1 39); do
    for p in 0 1 2; do [ -f ../../lean/Erdos883/MidCerts/${T}A${m}P$p.lean ] && { ./mkmid.sh Erdos883.MidCerts.${T}A${m}P$p || echo "FAILED ${T}A${m}P$p" >> build_log.txt; }; done
    ./mkmid.sh Erdos883.MidCerts.${T}A$m || echo "FAILED ${T}A$m" >> build_log.txt; done
  for m in $(seq -f "%02g" 1 19); do ./mkmid.sh Erdos883.MidCerts.${T}S$m || echo "FAILED ${T}S$m" >> build_log.txt; done
  ./mkmid.sh Erdos883.MidCerts.${T}K; ./mkmid.sh Erdos883.MidCerts.${T}Box && ./mkmid.sh Erdos883.MidCerts.${T}Strip && ./mkmid.sh Erdos883.MidCerts.${T}All
  echo "INTERVAL DONE $T $(date)" >> build_log.txt
done
./mkmid.sh Erdos883.MidCertsAll 3000
echo "DRIVE REST DONE $(date)" >> build_log.txt
