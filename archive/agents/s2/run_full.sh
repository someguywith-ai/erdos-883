#!/bin/bash
cd /home/user/erdos883/agents/s2
S=/tmp/claude-0/-home-user/077f5d16-8b2a-5a67-b0e8-659c705f245b/scratchpad
OUT=$S/s2_screen_84590br.json NP=3 python3 cert_s2.py float 84590 533 799 6.1e-6 > out_full_float_84590.txt 2>&1
OUT=$S/s2_screen_84590br.json NP=3 python3 cert_s2.py exact 84590 533 799 6.1e-6 > out_full_exact_84590.txt 2>&1
for n in 100000 150000; do
 OUT=$S/s2_screen_$n.json NP=3 python3 cert_s2.py float $n 533 799 6.1e-6 > out_full_float_$n.txt 2>&1
 python3 runs.py $n $S/s2_screen_$n.json > out_runs_$n.txt 2>&1
done
echo done > $S/s2_done.txt
