#!/bin/bash
/home/user/erdos883/agents/f6/chk.sh "$1" 100000 | grep -E "error|⊢|^  [a-z]|^ [a-z] :=|Did not find|pattern" | grep -v "^  \[" | head -${2:-80}
