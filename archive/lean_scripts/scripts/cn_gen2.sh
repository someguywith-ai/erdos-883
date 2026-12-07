#!/bin/bash
# cn_gen2.sh nlo nhi : generate certificates with the improved cover (SPLIT=2, two processes in
# parallel), union-bound tables (UB=1, checked by CnTab2) and the lane-based leaf check (CnCheck3),
# into Erdos883/CnCerts2/.
cd /home/user/erdos883/lean
T=$(mktemp -d)
mid=$(( ($1 + $2) / 2 ))
BCACHE=1 HINT=1 UB=1 LIFT=1 SPLIT=2 scripts/cn_gen2 $1 $mid $T > /home/user/erdos883/agents/l8/gen2_$1_$2.a.txt &
BCACHE=1 HINT=1 UB=1 LIFT=1 SPLIT=2 scripts/cn_gen2 $((mid+1)) $2 $T > /home/user/erdos883/agents/l8/gen2_$1_$2.b.txt &
wait
cat /home/user/erdos883/agents/l8/gen2_$1_$2.a.txt /home/user/erdos883/agents/l8/gen2_$1_$2.b.txt > /home/user/erdos883/agents/l8/gen2_$1_$2.txt
grep -q FAIL /home/user/erdos883/agents/l8/gen2_$1_$2.txt && { echo "generator FAIL"; exit 1; }
for n in $(seq $1 $2); do f=$T/$(printf "N%04d" $n).lean; [ -f $f ] || continue
  grep -q "^$n .*PASS" /home/user/erdos883/agents/l8/gen2_$1_$2.txt || { echo "no PASS line for $n"; exit 1; }
  python3 scripts/cn_conv.py $f Erdos883/CnCerts2/$(basename $f) || exit 1; done
rm -rf $T
