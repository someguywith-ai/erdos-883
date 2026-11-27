#!/bin/bash
cd /home/user/erdos883/agents/s3
for n in 3000 8000 15503 20001 30000 45000 60001 80000 100000 120001 140316; do ./pipe_k $n $n 1 0 30 0 out/denserm.txt 140400 0 1; done
# dense k (stride) AND dense r,m on two n
for n in 20000 60001; do N=$((n/3)); ./pipe_k $n $n 1 0 30 0 out/denserm_k.txt 140400 $((N/200+1)) 1; done
