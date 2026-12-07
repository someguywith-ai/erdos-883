#!/bin/bash
for n in "$@"; do for m in $(seq 1 $((n/6))); do
 r=$(CAP=100 HD=0 timeout 300 ./kill2 $n 1 0 $m $m); [ -z "$r" ] && r="n=$n m=$m: TIMEOUT(300s)"; echo "$r"; done; done
