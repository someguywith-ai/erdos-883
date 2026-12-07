#!/bin/bash
cd /home/user/erdos883/lean
until [ $(grep -c "rc=" /home/user/erdos883/agents/l12/t0701.txt) -ge 2 ]; do sleep 5; done
for f in Erdos883/CnCerts4/Q1001.lean /home/user/erdos883/agents/l12/certs/LQ1001.lean /home/user/erdos883/agents/l12/certs/LG1001.lean /home/user/erdos883/agents/l12/certs/LQ1997.lean /home/user/erdos883/agents/l12/certs/LG1997.lean /home/user/erdos883/agents/l12/certs/LQ2999.lean /home/user/erdos883/agents/l12/certs/LG2999.lean; do echo "$f $(./scripts/cn4_check.sh $f | head -3 | tr '\n' ' ')"; done
