#!/bin/bash
# compile one .c to obj/<flattened>.o ; Erdos883 modules at -O3, deps at -O1
f=$1
o=obj/$(echo "$f" | sed 's|.*/build/ir/||; s|/|_|g; s|\.c$|.o|')
[ -f "$o" ] && exit 0
case "$f" in *lean/.lake/build/ir/Erdos883*) O=-O3;; *) O=-O1;; esac
leanc -c $O -DNDEBUG -o "$o.tmp" "$f" && mv "$o.tmp" "$o"
