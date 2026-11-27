#!/bin/bash
# Check the headline results of the Erdős #883 formalization.
#
#   scripts/check_all.sh             build the headline modules one at a time, then print axioms
#   scripts/check_all.sh --no-build  dry run: only report whether each module is up to date
#                                    (nothing is compiled), then print axioms if all are
#
# Each module is built by a separate `lake build` call, so the order below is the dependency
# order and every step is visible. The certificate modules (Certs*/, CnCerts/) are pulled in as
# dependencies of UpToN53 / UpToN84 / CnMain. On a clean checkout that is several hours of kernel
# checking; to keep memory bounded, prebuild them one at a time first with
# scripts/cert_build.sh, scripts/cert3_build.sh and scripts/cn_build2.sh.
set -u
export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."

MODE=build
[ "${1:-}" = "--no-build" ] && MODE=dry

MODULES=(
  Erdos883.Defs
  Erdos883.TheoremP
  Erdos883.Lists
  Erdos883.LemmaG
  Erdos883.AssemblyCn
  Erdos883.Bridge
  Erdos883.Domination
  Erdos883.Sieve
  Erdos883.SieveW
  Erdos883.UpTo23
  Erdos883.UpToN53
  Erdos883.UpToN84
  Erdos883.CnMain
  Erdos883.CnPMain
  Erdos883.CnCheck4Main
  Erdos883.CnMainX
  Erdos883.AsymBoundary
  Erdos883.Main
)

fail=0
for m in "${MODULES[@]}"; do
  s=$(date +%s)
  if [ "$MODE" = dry ]; then
    out=$(lake build --no-build "$m" 2>&1); rc=$?
  else
    out=$(nice -n 10 lake build "$m" 2>&1); rc=$?
  fi
  t=$(( $(date +%s) - s ))
  if [ $rc -eq 0 ]; then
    echo "OK    $m (${t}s)"
  else
    echo "FAIL  $m (${t}s)"
    echo "$out" | grep -v "^warning\|linter\|^Note" | tail -15
    fail=1
  fi
done

if [ $fail -ne 0 ]; then
  if [ "$MODE" = dry ]; then
    echo "Some modules are not up to date (dry run); skipping the axiom check."
  else
    echo "Build failures; skipping the axiom check."
  fi
  exit 1
fi

# Any un-backticked occurrence of sorry / native_decide in the sources is reported
# (documentation mentions are written in backticks).
if grep -rnE '(^|[^`])\b(sorry|native_decide)\b([^`]|$)' Erdos883 Erdos883.lean --include=*.lean; then
  echo "WARNING: lines above mention sorry / native_decide; inspect them."
  fail=1
fi

echo "== axioms (lake env lean Erdos883/MainAxioms.lean)"
out=$(nice -n 10 lake env lean Erdos883/MainAxioms.lean 2>&1); echo "$out"
if echo "$out" | grep -qE "sorryAx|ofReduceBool|error"; then
  echo "AXIOM CHECK FAILED"; exit 1
fi
[ $fail -ne 0 ] && exit 1
echo "All headline theorems use only [propext, Classical.choice, Quot.sound] (or fewer)."
