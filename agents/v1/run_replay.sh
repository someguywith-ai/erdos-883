#!/bin/bash
# per-module kernel replay; kills a run whose RSS exceeds 7 GB
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
for m in "$@"; do
  nice -n 10 lake env lean --run ../agents/v1/Replay.lean $m > /tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad/rp_cur.txt 2>&1 &
  pid=$!; peak=0
  while kill -0 $pid 2>/dev/null; do
    r=$(pgrep -f "Replay.lean $m" | xargs -r ps -o rss= -p | sort -n | tail -1); r=${r:-0}
    [ "$r" -gt "$peak" ] && peak=$r
    if [ "$r" -gt 12500000 ]; then pkill -f "Replay.lean $m"; echo "[$m KILLED rss>12.5GB]"; fi
    sleep 2
  done
  wait $pid; ec=$?
  tail -2 /tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad/rp_cur.txt
  echo "[$m exit=$ec peakRSS=$((peak/1024))MB]"
done
