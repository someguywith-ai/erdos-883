#!/bin/bash
while true; do
  u=$(cat /sys/fs/cgroup/memory/process_api/*/claude-code-bash/memory.usage_in_bytes 2>/dev/null | head -1)
  r=$(grep "^rss " /sys/fs/cgroup/memory/process_api/*/claude-code-bash/memory.stat | awk '{print int($2/1048576)}')
  if [ "$r" -gt 4000 ]; then echo "$(date +%T) usage=$((u/1048576)) rss=$r $(ps -eo rss,args --sort=-rss | head -3 | cut -c1-120 | tr '\n' '|')" >> /home/user/erdos883/agents/l8/mem_log.txt; fi
  sleep 2
done
