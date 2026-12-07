#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
for k in $(seq 284 291); do M=$(printf "Q%04d" $((6*k-1)));
  echo "$M $(python3 scripts/cnp_run.py lake build Erdos883.CnCerts4.$M 2>&1 | head -4 | tr '\n' ' ')"; done
echo "MAIN $(python3 scripts/cnp_run.py lake build Erdos883.CnCheck4Main 2>&1 | head -6 | tr '\n' ' ')"
