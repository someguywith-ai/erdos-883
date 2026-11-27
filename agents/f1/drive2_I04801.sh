#!/bin/bash
# F1: build remaining certificate modules of [4801,6544] one at a time (parts first). Log: build_log.txt
cd /home/user/erdos883/agents/f1; D=/home/user/erdos883/lean/Erdos883/MidCerts
for m in $(seq -f "%02g" ${START:-11} 39); do
  for p in 0 1 2; do [ -f $D/I04801A${m}P$p.lean ] && { ./mkmid.sh Erdos883.MidCerts.I04801A${m}P$p || echo "FAILED A${m}P$p" >> build_log.txt; }; done
  ./mkmid.sh Erdos883.MidCerts.I04801A$m || echo "FAILED A$m" >> build_log.txt; done
for m in $(seq -f "%02g" 1 19); do ./mkmid.sh Erdos883.MidCerts.I04801S$m || echo "FAILED S$m" >> build_log.txt; done
./mkmid.sh Erdos883.MidCerts.I04801K
./mkmid.sh Erdos883.MidCerts.I04801Box && ./mkmid.sh Erdos883.MidCerts.I04801Strip && ./mkmid.sh Erdos883.MidCerts.I04801All
echo "DRIVE DONE $(date)" >> build_log.txt
