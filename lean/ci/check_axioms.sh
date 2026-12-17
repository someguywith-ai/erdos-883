#!/usr/bin/env bash
# Run from lean/ after a full build. Fails unless both theorems depend on exactly the three standard axioms.
set -euo pipefail
out=$(lake env lean ci/Axioms.lean 2>&1)
echo "$out"
expected="depends on axioms: [propext, Classical.choice, Quot.sound]"
n=$(grep -c -F "$expected" <<<"$out" || true)
if [ "$n" -ne 2 ] || grep -q -i -E "sorry|error" <<<"$out"; then
  echo "AXIOM CHECK FAILED" >&2
  exit 1
fi
echo "AXIOM CHECK PASSED"
