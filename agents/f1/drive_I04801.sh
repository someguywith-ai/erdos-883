#!/bin/bash
# F1: build all certificate modules of [4801,6544] one at a time (nice, anon cap 2500 MB). Log: build_log.txt
cd /home/user/erdos883/agents/f1
for m in $(seq -f "%02g" 1 39); do ./mkmid.sh Erdos883.MidCerts.I04801A$m || echo "FAILED A$m" >> build_log.txt; done
for m in $(seq -f "%02g" 1 19); do ./mkmid.sh Erdos883.MidCerts.I04801S$m || echo "FAILED S$m" >> build_log.txt; done
./mkmid.sh Erdos883.MidCerts.I04801K
./mkmid.sh Erdos883.MidCerts.I04801Box && ./mkmid.sh Erdos883.MidCerts.I04801Strip && ./mkmid.sh Erdos883.MidCerts.I04801All
echo "DRIVE DONE $(date)" >> build_log.txt
