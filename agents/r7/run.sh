#!/bin/bash
# usage: run.sh n ; writes out_n.txt with timing
n=$1; s=$(date +%s.%N)
CAP=100 HD=0 ./kill2 $n > out_$n.txt
e=$(date +%s.%N); echo "wall_seconds=$(echo "$e - $s"|bc)" >> out_$n.txt
