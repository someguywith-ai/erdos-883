#!/bin/bash
# run a lean command under nice, monitoring RSS and anon RSS; kill if anon RSS > LIMIT_KB (default 4 GB)
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
LIMIT=${LIMIT_KB:-4194304}
OUT=$1; shift
nice -n 10 "$@" > $OUT 2>&1 &
pid=$!; peak=0; peakA=0
while kill -0 $pid 2>/dev/null; do
  for p in $(pgrep -P $pid) $(pgrep -f "lean.*$(basename "${@: -1}")") ; do :; done
  pids=$(pstree -pT $pid | grep -o '([0-9]*)' | tr -d '()')
  tot=0; anon=0
  for p in $pids; do
    r=$(awk '/^VmRSS/{print $2}' /proc/$p/status 2>/dev/null); a=$(awk '/^RssAnon/{print $2}' /proc/$p/status 2>/dev/null)
    tot=$((tot+${r:-0})); anon=$((anon+${a:-0}))
  done
  [ $tot -gt $peak ] && peak=$tot; [ $anon -gt $peakA ] && peakA=$anon
  if [ $anon -gt $LIMIT ]; then echo "KILLED anon>$LIMIT" >> $OUT; pkill -P $pid; kill $pid; fi
  sleep 1
done
wait $pid; ec=$?
echo "[exit=$ec peakRSS=$((peak/1024))MB peakAnon=$((peakA/1024))MB]" | tee -a $OUT
