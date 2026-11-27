#!/bin/bash
# L7: build the listed Certs3 modules ("n m" pairs on stdin; "n 0" = predecessor module), one at a time.
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
T=/home/user/erdos883/agents/l7/trees; LOG=${LOG:-scripts/cert3_build.log}
while read n m; do
  if [ "$m" = 0 ]; then
    grep -q "^PredN$n rc=0" $LOG && continue
    python3 scripts/cert3_emit.py pred $n 2>> $LOG
    python3 scripts/cert_mem.py nice -n 10 lake build Erdos883.Certs3.PredN$n > /tmp/b3_pred$n.out 2>&1
    echo "PredN$n $(tail -1 /tmp/b3_pred$n.out)" >> $LOG
    continue
  fi
  k=$((2*m+1))
  grep -q "^N${n}C$k rc=0" $LOG && continue
  python3 scripts/cert3_emit.py cert $n $m $T/N${n}C$k.txt 300 2>> $LOG
  python3 scripts/cert_mem.py nice -n 10 lake build Erdos883.Certs3.N${n}C$k > /tmp/b3_N${n}C$k.out 2>&1
  echo "N${n}C$k $(tail -1 /tmp/b3_N${n}C$k.out)" >> $LOG
done
echo "LIST DONE" >> $LOG
