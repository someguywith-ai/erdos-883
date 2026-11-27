#!/bin/bash
cd /home/user/erdos883/agents/s3
# all-k (stride 1) for n<=30000; stride ~N/3000 above
for n in 15503 15999 17001 20000 22222 25000 27777 30000; do ./pipe_k $n $n 1 0 30 1 out/densek.txt 140400 1 0; done
for n in 35000 45000 60001 75000 90000 105000 120000 140316; do N=$((n/3)); s=$((N/3000+1)); ./pipe_k $n $n 1 0 30 0 out/densek.txt 140400 $s 0; done
