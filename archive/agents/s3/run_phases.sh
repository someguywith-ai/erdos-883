#!/bin/bash
cd /home/user/erdos883/agents/s3
LO=31936; HI=140316
for rho in 0 8 4 12 2 10 6 14 1 9 5 13 3 11 7 15; do
  for w in 0 1 2; do
    ./pipe_k $LO $HI 48 $((rho+16*w)) 30 50 out/ph_${rho}_$w.txt > /dev/null 2>&1 &
  done
  wait
  echo "phase $rho done $(date)" >> out/phases.log
done
