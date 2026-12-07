#!/bin/bash
# chunk.sh lo hi : prepare certs lo..hi (split for memory), build them one at a time under a
# 2900 MB anon-memory guard, regenerate CnMain with checkpoints 500,600,..,hi, build CnMain + Main.
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
A=/home/user/erdos883/agents/l11; LOG=$A/build_log.txt; BUDGET=${BUDGET:-55000}
lo=$1; hi=$2
echo "chunk $lo-$hi start $(date)" >> $LOG; c0=$(date +%s)
# 1. prepare
for n in $(seq $lo $hi); do M=$(printf "N%04d" $n)
  if [ -f $A/raw/$lo/$M.lean ]; then
    grep -q "^$n .*PASS" $A/raw/gen_${lo}.txt || { echo "no PASS line for $n" >> $LOG; exit 1; }
    python3 scripts/cn_conv.py $A/raw/$lo/$M.lean $A/conv_$M.lean || { echo "conv FAIL $n" >> $LOG; exit 1; }
    src=$A/conv_$M.lean
  elif [ -f /home/user/erdos883/agents/l8/unbuilt/$M.lean ]; then src=/home/user/erdos883/agents/l8/unbuilt/$M.lean
  else continue; fi
  python3 $A/split_cert.py $src Erdos883/CnCerts2/$M.lean $BUDGET >> $A/split_log.txt || { echo "split FAIL $n" >> $LOG; exit 1; }
  rm -f $A/conv_$M.lean
done
# 2. build
build() { # $1 target, $2 outfile ; returns lake rc, logs peak anon of lean children
  nice -n 10 lake build $1 > $2 2>&1 & local lp=$! pk=0
  while kill -0 $lp 2>/dev/null; do
    for p in $(pgrep -P $lp); do a=$(awk '/RssAnon/{print int($2/1024)}' /proc/$p/status 2>/dev/null)
      [ -n "$a" ] && [ "$a" -gt $pk ] && pk=$a
      [ -n "$a" ] && [ "$a" -gt 2900 ] && { echo "MEMKILL $1 anon=$a" >> $LOG; kill $p; }
    done; sleep 1; done
  wait $lp; local rc=$?; PEAK=$pk; return $rc
}
for n in $(seq $lo $hi); do M=$(printf "N%04d" $n)
  [ -f Erdos883/CnCerts2/$M.lean ] || continue
  s=$(date +%s)
  if build Erdos883.CnCerts2.$M $A/out/build_$M.out; then echo "$n OK $(( $(date +%s)-s ))s peak=${PEAK}MB" >> $LOG
  else echo "$n FAIL $(( $(date +%s)-s ))s peak=${PEAK}MB" >> $LOG; grep -i "error" $A/out/build_$M.out | head -5 >> $LOG; exit 1; fi
done
# 3. CnMain
cps=$(seq 500 100 $hi | tr '\n' ' ')
python3 $A/cn_main.py $hi $cps || { echo "cn_main FAIL" >> $LOG; exit 1; }
s=$(date +%s)
if build Erdos883.CnMain $A/out/cnmain_$hi.out; then echo "CnMain $hi OK $(( $(date +%s)-s ))s peak=${PEAK}MB" >> $LOG
else echo "CnMain $hi FAIL" >> $LOG; tail -30 $A/out/cnmain_$hi.out >> $LOG; exit 1; fi
s=$(date +%s)
if build Erdos883.Main $A/out/main_$hi.out; then echo "Main OK $(( $(date +%s)-s ))s peak=${PEAK}MB" >> $LOG
else echo "Main FAIL after $hi" >> $LOG; tail -30 $A/out/main_$hi.out >> $LOG; exit 1; fi
echo "chunk $lo-$hi DONE total $(( $(date +%s)-c0 ))s $(date)" >> $LOG
touch $A/chunk_$lo.done
