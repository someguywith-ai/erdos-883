#!/bin/bash
# estimate node counts for n in $1..$2, all m, settings from env
cd /home/user/erdos883/agents/l7
for n in $(seq $1 $2); do for m in $(seq 2 $((n/6))); do
  s=$(date +%s.%N); r=$(DOM=1 PREC2=1 WGT=${WGT:-1} timeout ${TO:-900} nice -n 10 ./cert3_gen $n $m ${CAP:-100000} 2>&1 | grep "n=" ); e=$(date +%s.%N)
  echo "$r time=$(echo "$e - $s" | bc)" ; done; done
