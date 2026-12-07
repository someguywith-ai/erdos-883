#!/bin/bash
set -e
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
nice lake env lean --root=/home/user/erdos883/agents/g5/eval -c /home/user/erdos883/agents/g5/eval/KEval.c /home/user/erdos883/agents/g5/eval/KEval.lean
cd /home/user/erdos883/agents/g5/eval
leanc -c -O3 -DNDEBUG -o KEval.o KEval.c
leanc -o keval KEval.o $(sed 's|.*/build/ir/||; s|/|_|g; s|\.c$|.o|; s|^|obj/|' cfiles2.txt)
