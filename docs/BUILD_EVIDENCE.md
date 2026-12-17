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

## Public rebuild on GitHub Actions (2026-12-17)

The workflow [`.github/workflows/rebuild.yml`](../.github/workflows/rebuild.yml) ("Full rebuild") rebuilt the whole project from source on GitHub-hosted runners.

| Item | Value |
|---|---|
| Run | [50027755244](https://github.com/someguywith-ai/erdos-883/actions/runs/50027755244) |
| Commit | `d271566fd5d5569907d3aa1f1dc6f247375ac920` |
| Result | **success**: 42 of 42 jobs passed (base, 40 shards, final) |
| What was rebuilt | All 4,716 Erdos883 modules, compiled and kernel-checked from source: 254 in the base job, 4,428 across the 40 shards, and 34 in the final job. Mathlib was taken from its official pre-built cache (`lake exe cache get`). |
| Toolchain | `leanprover/lean4:v4.36.0`, installed by elan from `lean/lean-toolchain` |

Timing (UTC):

| Phase | Start → end | Duration |
|---|---|---|
| Base job | 10:07:00 → 10:37:38 | 31 min |
| 40 shard jobs | 10:37:41 → 13:53:56 | 3 h 16 min overall; each shard took 19–72 min, mean 43 min |
| Final job | 13:53:59 → 14:00:40 | 7 min |
| Whole run | 10:07:00 → 14:00:40 | about 3 h 54 min |

Key lines from the final job's log:

```
# Check every shard module is up to date
All targets up-to-date (11603 jobs).

# Build remaining top-level modules
ℹ [11370/11376] Built Erdos883.Final (5.5s)
⚠ [11372/11376] Built Erdos883.FormalConjectures883 (6.3s)
Build completed successfully (11376 jobs).

# Confirm whole project is up to date
All targets up-to-date (11376 jobs).

# Check axioms
'Erdos883.erdos883' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.erdos_883.parts.i' depends on axioms: [propext, Classical.choice, Quot.sound]
AXIOM CHECK PASSED
```

The `⚠` on `FormalConjectures883` marks two warnings. Both say that the file imports Mathlib modules that are designed for Lean's module system. They do not affect the result.

The full logs are on the run page while GitHub keeps them (90 days by default). The per-job build outputs were stored for only 3 days.

## What has not been independently re-checked

Every module has now been compiled and kernel-checked twice:
- once by the original build, recorded in the logs above;
- once in the public GitHub Actions run above, from a clean checkout.

Earlier, an independent kernel replay had re-checked every non-certificate module and 53 randomly sampled certificate modules. A second kernel (nanoda) had also passed the statement and a sample of certificates.

What remains:
- **No outside rebuild yet.** The GitHub Actions rebuild used this project's own workflow and scripts, and Mathlib's pre-built cache. No one outside the project has yet repeated the rebuild. `bash lean/ci/rebuild.sh` does it with one command (see the README).
- **No second-kernel check of all certificates.** The second kernel (nanoda) has checked only a sample of the certificate modules, not all of them.
