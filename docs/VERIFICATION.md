# Independent verification of `Erdos883.erdos883 : MainConjecture` (2026-11-27)

Three independent auditor agents checked the result. Their full reports are in `archive/agents/v8`, `archive/agents/v9` and `archive/agents/v10`, each as `REPORT.md`.

| Question | Auditor | Result |
|---|---|---|
| Is the right problem proved? | V8 | Yes. The statement is exactly Erdős #883 Question 1 ("all odd cycles of length ≤ n/3+1"), for every n. No discrepancy was found. Question 2 (K(1,ℓ,ℓ), already solved by Sárközy in 1999) is not covered. |
| Is the Lean proof trustworthy? | V9 | Yes. Axioms are only [propext, Classical.choice, Quot.sound], the build is up to date, and Mathlib is the genuine v4.36.0. 15,550 constants were re-checked in a fresh kernel environment, covering all non-certificate modules plus 53 sampled certificate modules, with 0 rejections. A negative control was rejected as expected. A second kernel (nanoda) passed a subset. |
| Does the mathematics make sense? | V10 | Yes. Exhaustive search over every A of size f(n)+1 for n ≤ 50 found 0 counterexamples. A further 468k near-extremal sets for n ≤ 100 also found 0. The threshold is sharp, every case of n and m is covered, and nothing contradicts the literature. |

## Open caveats
- ~~About 3,300 certificate modules were kernel-checked only by the original build.~~ **Addressed (2026-12-17).** The whole project was rebuilt from source on GitHub-hosted runners with public logs ([run 50027755244](https://github.com/someguywith-ai/erdos-883/actions/runs/50027755244)), with the standard axioms only. A rebuild by a third party is still welcome. See `BUILD_EVIDENCE.md`.
- ~~The toolchain binary was not verified against an official release.~~ **Resolved (2026-12-08).** The toolchain archive is byte-identical to the official Lean v4.36.0 release, and all 18,248 installed files match it. See `BUILD_EVIDENCE.md`.
- erdosproblems.com was unreachable from the sandbox. The problem text was taken from mirrors (google-deepmind/formal-conjectures and teorth/erdosproblems).
- Some historical comments remain in the development. The most visible stale ones (in `Defs.lean`, `Main.lean`, `AsymBoxT10.lean`, `AsymSpec.lean`) have since been corrected (comment-only edits).
- An independent human expert review is still recommended before any announcement.

## Update (2026-12-08)

- **Formal Conjectures form.** `lean/Erdos883/FormalConjectures883.lean` states Formal Conjectures' `erdos_883.parts.i` verbatim, together with the definitions it uses, copied verbatim. It proves the statement from `Erdos883.erdos883`. Axioms: `[propext, Classical.choice, Quot.sound]`.
- **An external review** ([erdosproblemaday.com](https://erdosproblemaday.com/submission/mjvtz9)) independently confirmed that the Lean statement is equivalent to Formal Conjectures' Question 1, and found no `sorry`, added axiom or `native_decide`. It recorded the result as **unverified**, because the reviewers did not rebuild the project.

## Update (2026-12-17)

- **Public rebuild.** The GitHub Actions workflow `.github/workflows/rebuild.yml` rebuilt all modules from source. [Run 50027755244](https://github.com/someguywith-ai/erdos-883/actions/runs/50027755244) succeeded: 42 of 42 jobs passed, and `Erdos883.erdos883` and `Erdos883.erdos_883.parts.i` both depend on exactly `[propext, Classical.choice, Quot.sound]`.
