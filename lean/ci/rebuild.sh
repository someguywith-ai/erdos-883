#!/usr/bin/env bash
# One-command full rebuild of the Erdős #883 formalization from source.
#
# Usage (from the repository root):   bash lean/ci/rebuild.sh
#
# Needs: git, curl, about 60 GB of free disk, and about 2.5 GB of RAM per CPU core
# (Lake runs one Lean process per core; some certificate modules peak near 2.5 GB).
# Mathlib is downloaded pre-built (`lake exe cache get`); every Erdos883 module is
# compiled and kernel-checked from source. About 100-150 CPU-hours in total:
# a few hours on a 64-core machine, several days on 4 cores.
set -euo pipefail
cd "$(dirname "$0")/.."

if ! command -v lake >/dev/null 2>&1; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi

if [ -d .lake/build/lib/lean/Erdos883 ]; then
  echo "Note: .lake/build already contains Erdos883 build outputs; they will be reused." >&2
  echo "For a from-scratch check, delete lean/.lake/build first." >&2
fi

lake --version
lake exe cache get
start=$(date +%s)
lake build 2>&1 | tee rebuild.log
lake build --no-build 2>&1 | tail -n 1
bash ci/check_axioms.sh 2>&1 | tee -a rebuild.log
echo "Wall time: $(( $(date +%s) - start )) s" | tee -a rebuild.log
