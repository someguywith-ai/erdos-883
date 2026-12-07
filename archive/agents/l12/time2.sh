#!/bin/bash
cd /home/user/erdos883/lean
until grep -q "^MAIN" /home/user/erdos883/agents/l12/build1750.txt; do sleep 10; done
D=/home/user/erdos883/agents/l12/certs
for f in $D/SH81575.lean $D/SH2999.lean $D/H2999.lean; do echo "$f $(./scripts/cn4_check.sh $f | head -3 | tr '\n' ' ')"; done
