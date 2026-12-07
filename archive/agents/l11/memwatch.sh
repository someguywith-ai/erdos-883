#!/bin/bash
# records per-lean-process max RssAnon (MB) and RSS
OUT=/home/user/erdos883/agents/l11/mem_log.txt
while true; do
  for p in $(pgrep -x lean); do
    a=$(awk '/RssAnon/{print int($2/1024)}' /proc/$p/status 2>/dev/null); r=$(awk '/VmRSS/{print int($2/1024)}' /proc/$p/status 2>/dev/null)
    [ -n "$a" ] && [ "$a" -gt 2000 ] && echo "$(date +%T) pid=$p anon=$a rss=$r $(tr '\0' ' ' </proc/$p/cmdline | cut -c1-110)" >> $OUT
  done
  sleep 2
done
