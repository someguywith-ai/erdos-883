#!/bin/bash
# generate trees for n in $1..$2 (all m), emitting to trees/; log to trees/gen.log
cd /home/user/erdos883/agents/l7
for n in $(seq $1 $2); do for m in $(seq 2 $((n/6))); do k=$((2*m+1))
  [ -s trees/N${n}C$k.txt ] && continue
  s=$(date +%s.%N)
  EMIT=1 DOM=1 ROT=1 WGT=1 nice -n 10 ./cert3_gen6 $n $m ${CAP:-10000} > trees/N${n}C$k.tmp 2> trees/N${n}C$k.err
  rc=$?; e=$(date +%s.%N)
  if [ $rc -eq 0 ]; then mv trees/N${n}C$k.tmp trees/N${n}C$k.txt; fi
  echo "$(grep n= trees/N${n}C$k.err) rc=$rc time=$(echo "$e - $s" | bc)" >> trees/gen.log
done; done
echo "GEN DONE $1 $2" >> trees/gen.log
