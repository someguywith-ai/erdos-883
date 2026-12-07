#!/bin/bash
# G1: build the 19 strip certificate modules one at a time (nice, Elab.async false in files).
cd /home/user/erdos883/lean; export PATH=$HOME/.elan/bin:$PATH
LOG=/home/user/erdos883/agents/g1/build_strip.log
for ia in $(seq -w 1 19); do
  m=Erdos883.AsymSoundCerts.AS$ia
  s=$(date +%s)
  nice lake build $m > /tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad/b_$ia.out 2>&1
  rc=$?
  echo "$m rc=$rc $(( $(date +%s) - s ))s $(grep -c 'error' /tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad/b_$ia.out) errors" >> $LOG
done
echo DONE >> $LOG
