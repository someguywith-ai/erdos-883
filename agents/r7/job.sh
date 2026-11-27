#!/bin/bash
n=$1; m=$2; s=$(date +%s.%N)
CAP=100 HD=0 ./kill2 $n 0 0 $m $m > o_${n}_$m.txt
e=$(date +%s.%N); echo "wall_seconds=$(echo "$e - $s"|bc)" >> o_${n}_$m.txt
