# Erdős Problem #883 (Question 1): a Lean 4 proof

This repository contains an independent formalization in Lean 4 with Mathlib of **Question 1 of
[Erdős Problem #883](https://www.erdosproblems.com/883)**. It is a machine-checked proof claim and has **not been refereed**.
Other people have made earlier claims on this question; see [Other claims](#other-claims-on-question-1).

> **Theorem.** Let $f(n)=\lfloor n/2\rfloor+\lfloor n/3\rfloor-\lfloor n/6\rfloor$ be the number of integers
> in $\{1,\dots,n\}$ that are divisible by 2 or 3.
> Let $A\subseteq\{1,\dots,n\}$ with $|A|>f(n)$.
> Then for **every** $1\le m\le n/6$, the coprime graph on $A$ contains a cycle of length $2m+1$.
> In this graph, $a$ and $b$ are adjacent iff $\gcd(a,b)=1$.

Equivalently, $G(A)$ contains every odd cycle of length at most $n/3+1$. This holds for **all** $n$, not only for large $n$.

The bound is sharp. The set of multiples of 2 or 3 has exactly $f(n)$ elements, and its coprime graph is bipartite, so it has no odd cycle.

## The Lean statement

[`lean/Erdos883/Defs.lean`](lean/Erdos883/Defs.lean):

```lean
def f (n : ℕ) : ℕ := n / 2 + n / 3 - n / 6

def HasCycle (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ c : Fin k → ℕ, Function.Injective c ∧ (∀ i, c i ∈ A) ∧
    ∀ i : Fin k, Nat.Coprime (c i) (c (finRotate k i))

def MainConjecture : Prop :=
  ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1)
```

[`lean/Erdos883/Final.lean`](lean/Erdos883/Final.lean):

```lean
theorem erdos883 : MainConjecture := ...
```

`#print axioms Erdos883.erdos883` gives `[propext, Classical.choice, Quot.sound]`.
These are Lean's three standard axioms. The proof uses no `sorry`, no `native_decide` and no added axioms. Every finite computation in it is checked by the Lean kernel with `decide +kernel`.

For readers who do not want to trust the project's definitions,
[`lean/Erdos883Explicit.lean`](lean/Erdos883Explicit.lean) restates the theorem with every definition unfolded. It mentions only Mathlib notions, and it is proved by `Erdos883.erdos883`.

## The Formal Conjectures statement

[`lean/Erdos883/FormalConjectures883.lean`](lean/Erdos883/FormalConjectures883.lean) states **`erdos_883.parts.i` verbatim**
from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/883.lean`). It copies verbatim the definitions that statement uses
(`SimpleGraph.cycleLengths`, `SimpleGraph.oddCycleLengths`, `Erdos883.coprimeGraph`), and proves the statement from `Erdos883.erdos883`:

```lean
theorem erdos_883.parts.i :
    ∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths
-- 'Erdos883.erdos_883.parts.i' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Formal Conjectures is pinned to Lean v4.33.1, while this project uses v4.36.0. So the theorem is checked here rather than inside
that repository.

## How the proof works

![Proof roadmap](docs/roadmap/roadmap.png)

1. **Reduce to $|A| = f(n)+1$.** A cycle in a subset of $A$ is also a cycle in $A$.
2. **Handle $m = 1$ separately (triangles).** Theorem P proves it for every $n$.
3. **For $m \ge 2$, measure the shape of $A$.** Put $q = n/6$.
   - $\kappa = k/q$, where $k$ is the number of elements of $A$ coprime to 6.
   - $\rho_T = r/q$, where $r$ is the number of odd multiples of 3 missing from $A$.
   - $\mu = m/q$.
4. **Two boundary cases.**
   - $\kappa > 2$: the cycle is built explicitly.
   - $\rho_T > 1$: the instance is reduced to $n' = 6\lfloor n/6\rfloor + 2$.
5. **Everything else is split by $n$.**
   - $n \le 4800$: per-$n$ certificates, a list of cycles for each $n$, checked by the kernel. Lean also proves $n \le 10000$ this way.
   - $4801 \le n < 81578$: seven intervals. Each uses certificate tables together with soundness theorems.
   - $n \ge 81578$: an analytic model with explicit error terms, consisting of
     - CRT atom counting,
     - Rankin tail bounds,
     - the Cell, Shift and Uniform lemmas,
     - a separate tail argument for $n \ge 3.7\cdot 10^7$.
6. **Three regimes, used in both the middle and large ranges.**
   - Small $\kappa$ ($\kappa < 1/20$).
   - 19 "strip" boxes, the tight edge with $\rho_T \approx \kappa$ and $\mu \approx 1$.
   - All other boxes of side $1/20$ in $(\kappa, \rho_T, \mu)$-space. These are discharged by about 870 kernel-checked certificate modules.

[`docs/erdos883_full.pdf`](docs/erdos883_full.pdf) gives the human-readable argument. **Note:** that manuscript predates the
formalization. It uses partly different thresholds, for example a computation up to $n = 140316$ in place of the Lean split at
$81578$. Where the two differ, the Lean development is the authoritative proof.

## Building and checking

Requirements:
- Linux or macOS with [elan](https://github.com/leanprover/elan).
- The toolchain is pinned in `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`). Mathlib is pinned to `v4.36.0` in `lean/lake-manifest.json`.

```bash
cd lean
lake exe cache get              # prebuilt Mathlib
lake build Erdos883.Final       # builds the proof; prints the axioms of Erdos883.erdos883 at the end
lake env lean Erdos883Explicit.lean   # optional: the fully unfolded statement
```

**Cost.** The import closure has about 11,000 build jobs, most of them generated certificate modules.
- **Time:** on one core this takes several days, and the asymptotic box certificates alone took about 40 hours. Lake runs jobs in parallel, so the wall-clock time falls roughly with the number of cores.
- **Memory:** some certificate modules need up to about 2.5 GB each, so allow about 2.5 GB of RAM per core Lake uses. If memory runs out, run the build in a VM or container limited to fewer CPUs.
- **Resuming:** the build is incremental. If it is interrupted, run the same command again and it continues where it stopped.

A successful build prints:

```
'Erdos883.erdos883' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To also check the Formal Conjectures form, run `lake build Erdos883.FormalConjectures883`.

**One-command rebuild.** `bash lean/ci/rebuild.sh` installs Lean if needed, downloads Mathlib's cache, builds the whole project, and fails unless both `Erdos883.erdos883` and `Erdos883.erdos_883.parts.i` depend on exactly `[propext, Classical.choice, Quot.sound]`. On a rented 64-core machine with about 160 GB of RAM this takes a few hours.

**Public rebuild on GitHub Actions.** The workflow [`.github/workflows/rebuild.yml`](.github/workflows/rebuild.yml) ("Full rebuild", started by hand from the Actions tab) rebuilds every Erdos883 module from source on GitHub's runners:
1. a base job builds the shared modules;
2. 40 parallel jobs each build one shard of certificate modules;
3. a final job combines their outputs, builds the top-level modules, confirms nothing is out of date, and runs the same axiom check.

**First full run (2026-12-17): passed.** [Run 50027755244](https://github.com/someguywith-ai/erdos-883/actions/runs/50027755244), on commit `d271566`, compiled and kernel-checked all 4,716 Erdos883 modules from source, with Mathlib taken from its official pre-built cache.
- All 42 jobs succeeded: the base job, all 40 shards and the final job. The whole run took about 3 h 54 min.
- The final job ended with `All targets up-to-date (11376 jobs).` and `AXIOM CHECK PASSED`. Both `Erdos883.erdos883` and `Erdos883.erdos_883.parts.i` depend on exactly `[propext, Classical.choice, Quot.sound]`.
- Details: [`docs/BUILD_EVIDENCE.md`](docs/BUILD_EVIDENCE.md#public-rebuild-on-github-actions-2026-12-17).

The shard lists in `lean/ci/` are generated by `lean/ci/make_partition.py` and checked by `lean/ci/check_partition.py`.

**Build evidence.** [`docs/BUILD_EVIDENCE.md`](docs/BUILD_EVIDENCE.md) records:
- the toolchain hashes; the toolchain used is byte-identical to the official Lean v4.36.0 release;
- the Mathlib commit;
- the original build logs, which list every certificate module with its exit code, time and peak memory;
- the final `lake build` log;
- the exact, comment-only differences between the built tree and this repository.

## Independent verification

Three separate audits were run after the proof was complete. Each auditor worked without access to the others' conclusions.
Full reports: [`docs/VERIFICATION.md`](docs/VERIFICATION.md).

- **Statement.** The Lean statement matches Erdős #883 Question 1 exactly. It holds for every $n$ and uses genuine Mathlib definitions.
- **Kernel replay.** 15,550 constants were re-checked through the kernel in a fresh environment with 0 rejections. They comprise every non-certificate module plus 53 random certificate modules. A deliberately falsified certificate was rejected. A second, independent kernel (nanoda) also passed the statement and a sample of certificates.
- **Mathematics.** Exhaustive search for $n \le 50$ found no counterexample. So did 468k near-extremal sets for $n \le 100$. The case split covers every $n$ and $m$.
- **Full rebuild from source (2026-12-17).** A public GitHub Actions run rebuilt every Erdos883 module, including all certificate modules, on GitHub's machines and passed the axiom check: [run 50027755244](https://github.com/someguywith-ai/erdos-883/actions/runs/50027755244).

## Other claims on Question 1

This work was developed independently of the claims below. As far as we know, none of them, and not this one either, has been refereed:

- **Donald Della Pietra (July 2026).** A proof claim with a Lean formalization: [donalddellapietra/erdos-883-proof](https://github.com/donalddellapietra/erdos-883-proof).
- **Cecil Jentges (October 2026).** An all-n argument: [wizardscurtain/erdos-883-ordered-weight-proof](https://github.com/wizardscurtain/erdos-883-ordered-weight-proof).
- **hamiltoneyeinc (2 December 2026).** A claimed Lean proof of the Formal Conjectures statement: [hamiltoneyeinc/erdos883-lean](https://github.com/hamiltoneyeinc/erdos883-lean) (Formal Conjectures pull request #9158).
- **creelie/erdos-sar.** A Lean/Zenodo project, also recorded in our manuscript: [creelie/erdos-sar](https://github.com/creelie/erdos-sar).

This project did not import or adapt code from any of them. During its literature check, one agent read the public README descriptions of `creelie/erdos-sar` and `wizardscurtain/erdos-883-ordered-weight-proof`, as recorded in `archive/agents/t4/REPORT.md`. The first three entries above are as listed in the [erdosproblemaday.com review](https://erdosproblemaday.com/submission/mjvtz9) of this repository.

## What is not covered

- **Question 2 of #883** is not formalized here. It asks for complete tripartite $K(1,\ell,\ell)$ subgraphs, and Sárközy solved it in 1999.
- **No referee yet.** Neither the manuscript nor the formalization has been refereed. The trust in the result rests on the Lean kernel check.
- **Rebuilt, but not by an outside party.** Every module, including all certificate modules, has now been rebuilt from source in a public
  GitHub Actions run ([run 50027755244](https://github.com/someguywith-ai/erdos-883/actions/runs/50027755244)). That run used this project's own workflow and
  Mathlib's pre-built cache. No one outside the project has yet repeated the rebuild; `bash lean/ci/rebuild.sh` does it with one command.

## How this was made

The proof and its formalization were developed with extensive use of AI: Anthropic's Claude, running as many coordinating
agents in Claude Code, under the direction of the repository owner. All mathematical claims used by the final theorem are
checked by the Lean kernel. The axiom check above is what certifies the result, not the AI's reasoning.
Independent human review is welcome. Please open an issue for questions or problems.

## Repository layout

| Path | Contents |
|---|---|
| `lean/` | The Lean project. `Erdos883/Final.lean` is the main theorem, and `Erdos883/Defs.lean` holds the definitions. See `lean/README.md` for a file map. |
| `docs/` | Roadmap figure, verification summary, and the manuscript (`erdos883_full.tex`/`.pdf`). |
| `archive/` | Working material, kept for transparency. It holds the agents' notes, logs, scripts, old manuscript versions and audit evidence. It is not needed to build or check the proof. |

## License

Apache License 2.0, the same as Mathlib. See [`LICENSE`](LICENSE).
