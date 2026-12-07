#!/bin/sh
# M1: full certificate runs (box grid, strip, small kappa) on the 7 intervals covering [4801, 81578].
cd "$(dirname "$0")"
for iv in "4801 6544" "6545 10000" "10000 16000" "16000 25000" "25000 33648" "33649 50000" "50000 81578"; do
  set -- $iv
  nice python3 -I m1smallk.py $1 $2 > out_smallk_$1_$2.txt 2>&1
  nice python3 -I m1strip.py  $1 $2 > out_strip_$1_$2.txt 2>&1
  nice python3 -I m1run.py    $1 $2 --np 3 --cushion 20 --out out_grid_$1_$2.json > out_grid_$1_$2.txt 2>&1
done
echo ALLDONE
