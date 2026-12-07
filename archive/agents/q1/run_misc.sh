#!/bin/sh
cd /home/user/erdos883/agents/q1
for n in 3001 5000 20000 81578 82557; do ./crit P $n $n 1 | BOXFRAC=0.3 ./q1chk Pbox $n 6 7; done > out_Pbox_misc.txt
TMW=64 ./crit P 140316 140316 1 | BOXFRAC=0.1 ./q1chk Pbox 140316 4 8 > out_Pbox_140316_tmw64.txt
for n in 500 2000 10000 50000 140316; do ./q1chk Ppt $n 3000 9; done > out_Ppt.txt
