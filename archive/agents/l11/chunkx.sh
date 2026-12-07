#!/bin/bash
# chunkx.sh S hi : mode-P chunk (S, hi]: generate + build interval certs, regenerate CnMainX with
# checkpoints S+100.., build CnMainX and Main. S = last CnMain checkpoint (1800).
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
A=/home/user/erdos883/agents/l11; LOG=$A/buildx_log.txt; S=$1; hi=$2; lo=$(( hi - 99 ))
echo "chunkx $lo-$hi start $(date)" >> $LOG; c0=$(date +%s)
build() { # $1 target, $2 outfile ; anon guard 2900 MB on lean children
  nice -n 10 lake build $1 > $2 2>&1 & local lp=$! pk=0; KILLED=0
  while kill -0 $lp 2>/dev/null; do
    for p in $(pgrep -P $lp); do a=$(awk '/RssAnon/{print int($2/1024)}' /proc/$p/status 2>/dev/null)
      [ -n "$a" ] && [ "$a" -gt $pk ] && pk=$a
      [ -n "$a" ] && [ "$a" -gt 2900 ] && { echo "MEMKILL $1 anon=$a" >> $LOG; KILLED=1; kill $p; }
    done; sleep 1; done
  wait $lp; local rc=$?; PEAK=$pk; return $rc
}
for k in $(seq $(( (lo + 1) / 6 )) $(( (hi + 1) / 6 ))); do M=$(printf "Q%04d" $((6*k-1)))
  [ -f .lake/build/lib/lean/Erdos883/CnCertsX/$M.olean ] && [ -f Erdos883/CnCertsX/$M.lean ] && continue
  for lim in 3000 1000; do
    LIM=$lim $A/genq.sh $k $k || { echo "genq FAIL $k" >> $LOG; exit 1; }
    s=$(date +%s)
    if build Erdos883.CnCertsX.$M $A/out/bx_$M.out; then echo "$M OK $(( $(date +%s)-s ))s peak=${PEAK}MB LIM=$lim" >> $LOG; break
    else echo "$M FAIL $(( $(date +%s)-s ))s peak=${PEAK}MB LIM=$lim" >> $LOG; grep -i "error" $A/out/bx_$M.out | head -5 >> $LOG
      [ $KILLED = 1 ] && [ $lim = 3000 ] && continue; exit 1; fi
  done
done
cps=$(seq $(( S + 100 )) 100 $hi | tr '\n' ' ')
python3 $A/cnx_main.py $S $cps || { echo "cnx_main FAIL" >> $LOG; exit 1; }
s=$(date +%s)
if build Erdos883.CnMainX $A/out/cnmainx_$hi.out; then echo "CnMainX $hi OK $(( $(date +%s)-s ))s peak=${PEAK}MB" >> $LOG
else echo "CnMainX $hi FAIL" >> $LOG; grep -A5 "error" $A/out/cnmainx_$hi.out | head -30 >> $LOG; exit 1; fi
s=$(date +%s)
if build Erdos883.Main $A/out/mainx_$hi.out; then echo "Main OK $(( $(date +%s)-s ))s" >> $LOG
else echo "Main FAIL after $hi" >> $LOG; tail -30 $A/out/mainx_$hi.out >> $LOG; exit 1; fi
echo "chunkx $lo-$hi DONE total $(( $(date +%s)-c0 ))s $(date)" >> $LOG
touch $A/chunkx_$hi.done
