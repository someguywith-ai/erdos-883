#!/bin/bash
for n in "$@"; do s=$(date +%s); ./hs $n > out_$n.txt 2>&1; echo "wall_seconds=$(( $(date +%s)-s ))" >> out_$n.txt; done
