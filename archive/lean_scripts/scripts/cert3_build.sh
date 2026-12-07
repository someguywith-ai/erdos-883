#!/bin/bash
# L7: generate + emit + build the Certs3 modules for n in [$1,$2], one module at a time.
# Log lines (nodes, generator time, build wall time, peak RSS) go to scripts/cert3_build.log.
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
T=/home/user/erdos883/agents/l7/trees; mkdir -p $T
LOG=scripts/cert3_build.log
for n in $(seq $1 $2); do
  python3 scripts/cert3_emit.py pred $n
  python3 scripts/cert_mem.py nice -n 10 lake build Erdos883.Certs3.PredN$n > /tmp/b3_pred$n.out 2>&1
  echo "PredN$n $(tail -1 /tmp/b3_pred$n.out)" >> $LOG
  for m in $(seq 2 $((n/6))); do k=$((2*m+1))
    if [ ! -s $T/N${n}C$k.txt ]; then
      s=$(date +%s); EMIT=1 DOM=1 PREC2=1 WGT=1 nice -n 10 /home/user/erdos883/agents/l7/cert3_gen $n $m ${CAP:-10000} > $T/N${n}C$k.tmp 2> $T/N${n}C$k.err && mv $T/N${n}C$k.tmp $T/N${n}C$k.txt
      echo "gen N${n}C$k $(grep n= $T/N${n}C$k.err) gentime=$(( $(date +%s) - s ))s" >> $LOG
    fi
    python3 scripts/cert3_emit.py cert $n $m $T/N${n}C$k.txt 300 2>> $LOG
    python3 scripts/cert_mem.py nice -n 10 lake build Erdos883.Certs3.N${n}C$k > /tmp/b3_N${n}C$k.out 2>&1
    echo "N${n}C$k $(tail -1 /tmp/b3_N${n}C$k.out)" >> $LOG
  done
done
echo "DONE $1 $2" >> $LOG
