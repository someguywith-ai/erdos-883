#!/bin/bash
cd /home/user/erdos883/agents/p1
python3 p1run.py 187891 400 --np 2 --out out/full_187891_M400.json > out/full_187891_M400.txt 2>&1
python3 p1run.py 1113959 400 --np 2 --out out/full_1113959_M400.json > out/full_1113959_M400.txt 2>&1
python3 p1run.py 1616615 400 --np 2 --out out/full_1616615_M400.json > out/full_1616615_M400.txt 2>&1
# tail: one reference at N_T=7,159,295 covering ALL n >= N_T: e* = sup e(n) N_T/n = 2048, THR coef sup = 66
python3 p1run.py 7159295 400 --e 2048 --thr 66 --np 2 --out out/full_tail_7159295_M400.json > out/full_tail_7159295_M400.txt 2>&1
echo done > out/queue_refs.done
