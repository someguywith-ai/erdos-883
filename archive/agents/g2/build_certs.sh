#!/bin/bash
# Builds G2's strip certificate modules one at a time (nice), then AsymZ2Final.
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
for i in $(seq -w 1 19); do
  echo "=== ZS$i $(date)" 
  nice lake build Erdos883.AsymZ2StripCerts.ZS$i 2>&1 | grep -E "error|Built Erdos883.AsymZ2StripCerts|build failed" 
done
echo "=== DONE $(date)"
