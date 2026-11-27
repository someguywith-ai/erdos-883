#!/bin/bash
cd /home/user/erdos883/agents/v2
./${GEN:-./gen_rp.sh} "$@"
for m in "$@"; do
  ./run_mon.sh /home/user/erdos883/agents/v2/rp_cur.txt lake env lean ../agents/v2/rp/$m.lean > /dev/null
  echo "== $m"; grep -v "^\[exit" rp_cur.txt | tail -3; tail -1 rp_cur.txt
done
echo DONE
