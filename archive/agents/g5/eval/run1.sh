#!/bin/bash
# Phase 1 driver: exact compiled eval of Box.boxCertAt, hint = P1's (M, option); resumable.
cd /home/user/erdos883/agents/g5/eval
job() { pi=$1; st=$2; en=$((st+400)); [ $en -gt 12180 ] && en=12180
  f=out/p${pi}_$(printf %05d $st).txt
  n=$((en-st)); [ -f $f ] && [ $(wc -l < $f) -eq $n ] && return
  nice -n 19 ./boxeval ladder $pi hints_p${pi}.txt $st $en > $f.tmp && mv $f.tmp $f; }
export -f job
for pi in 0 1 2 3 4; do for st in $(seq 0 400 12179); do echo "$pi $st"; done; done | xargs -P1 -L1 bash -c 'job $0 $1'
echo ALLDONE
