#!/bin/bash
# F1: build one MidCerts module with nice, report time and peak RSS of the lean child; kill above $2 MB (default 2500).
# usage: mkmid.sh Erdos883.MidCerts.I04801A05 [capMB]
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
T=$1; CAP=${2:-2500}; F=$(echo $T | tr . /).lean; LOG=/home/user/erdos883/agents/f1/build_log.txt
s=$(date +%s); nice -n 10 lake build $T > /tmp/claude-0/mk_$T.out 2>&1 & lp=$!; pk=0; killed=0
while kill -0 $lp 2>/dev/null; do
  for p in $(pgrep -f "bin/lean /home/user/erdos883/lean/$F"); do
    r=$(awk '/RssAnon/{print int($2/1024)}' /proc/$p/status 2>/dev/null)
    [ -n "$r" ] && [ "$r" -gt $pk ] && pk=$r
    [ -n "$r" ] && [ "$r" -gt $CAP ] && { kill $p; killed=1; }
  done; sleep 0.5; done
wait $lp; rc=$?
echo "$T rc=$rc time=$(( $(date +%s) - s ))s peakAnon=${pk}MB killed=$killed $(date +%H:%M)" | tee -a $LOG
[ $rc = 0 ] || grep -A6 "error" /tmp/claude-0/mk_$T.out | head -20
exit $rc
