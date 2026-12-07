#!/bin/bash
# usage: chk.sh file.lean  -- elaborate one file (no olean), filter warnings
cd /home/user/erdos883/lean; export PATH=$HOME/.elan/bin:$PATH
nice lake env lean "$1" 2>&1 | grep -v "deprecated\|^Hint\|^  [i̵]\|^$\|warning: unused\|i̵f̵\|^Note: This linter\|linter.unused" | head -${2:-60}
