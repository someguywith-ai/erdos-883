#!/bin/bash
# L13: compile one module to its olean (no lake build), lean run directly under the RSS-capped monitor.
# usage: scripts/cnp2_mk.sh Erdos883/CnP2Base.lean [LIMIT_MB]
cd /home/user/erdos883/lean
export LEAN_PATH=/home/user/erdos883/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/user/erdos883/lean/.lake/build/lib/lean:/root/lean-dl/lean-4.36.0-linux/lib/lean
f=$1; m=${f%.lean}; o=.lake/build/lib/lean/$m
mkdir -p $(dirname $o)
python3 scripts/cnp2_run.py ${2:-2900} /root/lean-dl/lean-4.36.0-linux/bin/lean -o $o.olean -i $o.ilean $f
