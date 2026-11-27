#!/bin/bash
# G5: build the BoxCertificates kernel certificates module by module (NOT launched by G5).
# usage: drive_cert.sh [JOBS]   (JOBS parallel lake builds of block modules, default 1;
#        each block module: ~100 boxes, ~210 s, ~1.75 GB anon / ~3.5 GB RSS)
# Order: plateau trees, block modules (B*), the heavy M=400 module (C0A12H00: ~36 s, ~5.4 GB anon,
# built alone), columns, plateaus, AsymBoxCertAll. Log: agents/g5/drive_cert.log
JOBS=${1:-1}
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
LOG=/home/user/erdos883/agents/g5/drive_cert.log
one() { m=$1; t0=$(date +%s)
  out=$(nice -n 19 /home/user/erdos883/agents/g5/tv.py lake build Erdos883.$m 2>&1)
  rc=$?; echo "$m rc=$rc time=$(( $(date +%s)-t0 ))s $(echo "$out" | grep -o 'peakAnon=[0-9]*MB') $(date +%H:%M)" >> $LOG
  [ $rc -ne 0 ] && echo "$out" | grep -A3 error | head -20 >> $LOG; }
export -f one; export LOG
for i in 0 1 2 3 4; do one AsymBoxCertP$i; done
one AsymBoxCertS
for h in Erdos883/AsymBoxCertC*H*.lean; do one $(basename $h .lean); done
ls Erdos883/AsymBoxCertC?A??B?.lean | xargs -n1 basename | sed 's/\.lean$//' | xargs -P $JOBS -n1 bash -c 'one $0'
for f in Erdos883/AsymBoxCertC?A??.lean; do one $(basename $f .lean); done
for i in 0 1 2 3 4; do one AsymBoxCertC$i; done
one AsymBoxCertAll
echo DONE >> $LOG
