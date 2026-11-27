#!/bin/bash
# L12: kernel-check one file (lake env lean), report wall time and peak RSS: cn4_check.sh file.lean
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
python3 scripts/cnp_run.py lake env lean "$1"
