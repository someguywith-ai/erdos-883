#!/bin/bash
# L7: build Certs3 modules for n in [$1,$2] as trees appear in agents/l7/trees (made by gen_all.sh).
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
T=/home/user/erdos883/agents/l7/trees; LOG=scripts/cert3_build.log
for n in $(seq $1 $2); do
  if ! grep -q "^PredN$n rc=0" $LOG; then
    python3 scripts/cert3_emit.py pred $n 2>> $LOG
    python3 scripts/cert_mem.py nice -n 10 lake build Erdos883.Certs3.PredN$n > /tmp/b3_pred$n.out 2>&1
    echo "PredN$n $(tail -1 /tmp/b3_pred$n.out)" >> $LOG
  fi
  for m in $(seq 2 $((n/6))); do k=$((2*m+1))
    grep -q "^N${n}C$k rc=0" $LOG && continue
    until [ -s $T/N${n}C$k.txt ]; do sleep 10; done
    python3 scripts/cert3_emit.py cert $n $m $T/N${n}C$k.txt 300 2>> $LOG
    python3 scripts/cert_mem.py nice -n 10 lake build Erdos883.Certs3.N${n}C$k > /tmp/b3_N${n}C$k.out 2>&1
    echo "N${n}C$k $(tail -1 /tmp/b3_N${n}C$k.out)" >> $LOG
  done
done
echo "BUILD DONE $1 $2" >> $LOG
