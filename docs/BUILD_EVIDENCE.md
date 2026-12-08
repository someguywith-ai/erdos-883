# Build evidence

This page records how the published proof was built and checked, so that others can repeat the check.

## Toolchain

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (pinned in `lean/lean-toolchain`) |
| Toolchain archive used | `lean-4.36.0-linux.tar.zst`, SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`, 607,649,028 bytes |
| Match with the official release | The archive above is **byte-identical** to `https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst` (same SHA-256). All 18,248 files of the installed toolchain directory match the official archive, with 0 differences, checked on 2026-12-08. |
| `bin/lean` | SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| `bin/lake` | SHA-256 `42678ccbc2605e2f892540dc7236e009fdd1224e823d104dfd72725d2f1a52d2` |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lean/lake-manifest.json`). An independent audit confirmed this is the upstream tag, and `git status` was clean in every package. |

## How the build was run

The project was built incrementally over several days on one 4-core machine with 15 GB of RAM.
- **Method:** the certificate modules were compiled one at a time by driver scripts, each module under `nice`, with no more than two Lean processes at once.
- **Records:** each module's exit code, wall time and peak memory were logged.
- **Final step:** a single `lake build Erdos883.Final` was then run over the whole import closure.

| Log | Contents |
|---|---|
| Final `lake build Erdos883.Final` (2026-11-27), excerpt below | It covers all 11,221 jobs: modules already compiled are "Replayed", and the last two are "Built". The full 188 KB log consists almost entirely of repeated `module system` import warnings, so only its closing lines are reproduced. |
| [`archive/agents/g5/drive_cert.log`](../archive/agents/g5/drive_cert.log) | Large-n box-certificate modules (`AsymBoxCert*`): 870 entries, all `rc=0`, with no failures, each with time and peak memory. |
| [`archive/agents/f1/build_log.txt`](../archive/agents/f1/build_log.txt) | Mid-range certificate modules (`MidCerts/`, seven intervals) and `MidCertsAll`. Every module ends `rc=0`. Some earlier attempts that hit a memory cap were rebuilt successfully, and no failure is left unresolved. |
| `archive/agents/l11/build_log.txt`, `buildx_log.txt` | Small-n `C(n)` certificate builds. |
| [`archive/agents/v9/nobuild.log`](../archive/agents/v9/nobuild.log) | An independent auditor's `lake build --no-build Erdos883.Final`, which printed "All targets up-to-date (11221 jobs)". |

Closing lines of the final build log:

```
ℹ [11218/11221] Built Erdos883.AsymBoxT10 (17s)
info: Erdos883/AsymBoxT10.lean:26:0: 'Erdos883.mainConjecture_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [11220/11221] Built Erdos883.Final (6.3s)
info: Erdos883/Final.lean:27:0: 'Erdos883.erdos883' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (11221 jobs).
```

## Sources: built tree vs. this repository

The logs above come from a source tree that differs from this repository's `lean/` in exactly these places:
- **Comment-only edits** in four files:
  - `Defs.lean`: the docstring of `MainConjecture`.
  - `Main.lean`: the module docstring.
  - `AsymSpec.lean`: the docstring of `BoxCertificates`.
  - `AsymBoxT10.lean`: the module docstring.

  No code changed. Each edited file was re-checked with `lake env lean` against the built tree, with the same axioms.
- **The root file `Erdos883.lean`** now also imports `Erdos883.Final` and `Erdos883.FormalConjectures883`.
- **The new file `Erdos883/FormalConjectures883.lean`** was added later (below). It was built with `lake build Erdos883.FormalConjectures883` (11,373 jobs, all up to date or replayed, and the new module built).

## Statement in Formal Conjectures form

`lean/Erdos883/FormalConjectures883.lean` states **`Erdos883.erdos_883.parts.i` verbatim** from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/883.lean`, checked against commit
`206ccec408f1501e43823c9ead102cd5b45e6a1f`).
- **Definitions:** it copies verbatim the definitions that statement uses: `SimpleGraph.cycleLengths` and `SimpleGraph.oddCycleLengths` (from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`) and `Erdos883.coprimeGraph`. A script compared the statement and the definitions with that commit and found them identical.
- **Proof:** it derives the theorem from `Erdos883.erdos883`.
- **Axioms:** `'Erdos883.erdos_883.parts.i' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- **Toolchain difference:** Formal Conjectures itself is pinned to Lean v4.33.1, while this project uses v4.36.0. So the file is checked in this project's environment, not inside the Formal Conjectures repository.

## What has not been independently re-checked

Of roughly 3,500 modules in the proof's dependency closure, an independent kernel replay covered:
- every non-certificate module;
- 53 randomly sampled certificate modules.

The remaining certificate modules (about 3,300) have been checked only by the original build's kernel run, as recorded in the logs above. A full independent rebuild costs several CPU-days. See the README for the commands.
