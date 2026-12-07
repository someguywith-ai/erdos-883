# Audit v8: is `Erdos883.erdos883 : MainConjecture` really Erdős Problem #883?

## Verdict
The Lean statement is a **faithful, exact formalization of Erdős #883, Question 1** (the open question,
"all odd cycles of length <= n/3+1"). The theorem checks with only the standard axioms
`[propext, Classical.choice, Quot.sound]`. I found **no discrepancy of any severity** for Q1.
**Question 2** of #883 (a complete tripartite subgraph K(1,l,l), already solved by Sárközy 1999) is
**not** covered. That question is a separate, already-solved part and does not reduce the Q1 result.

## 1. Official statement and the limits of what I could check
* `www.erdosproblems.com` did not resolve from this sandbox (getaddrinfo ENOTFOUND / proxy 403), and neither did
  `primereboot.pages.dev`, `combinatorics.org` (403 on the PDF), `emis.dsd.sztaki.hu` or `export.arxiv.org`.
  I did not work around the blocks, so I **could not read the live problem page directly**.
* Instead I used the two community mirrors of the site, fetched with curl on 2026-11-27 (copies are in `dl/`):
  - `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/883.lean` (docstrings copy the site text):
    > For A ⊆ {1,…,n} let G(A) be the graph with vertex set A, where two integers are joined by an edge if they are coprime.
    > Is it true that if |A| > ⌊n/2⌋ + ⌊n/3⌋ − ⌊n/6⌋ then G(A) contains all odd cycles of length ≤ n/3 + 1?
    > A problem of Erdős and Sárközy [ErSa97].
    >
    > (Part ii) Is it true that, for every ℓ ≥ 1, if n is sufficiently large and |A| > ⌊n/2⌋+⌊n/3⌋−⌊n/6⌋ then G(A) must
    > contain a complete (1,ℓ,ℓ) tripartite graph on 2ℓ+1 vertices? — The second question was solved by Sárközy [Sa99],
    > who proved this with ℓ ≫ log n/log log n.
    Tags: part i `research open`, part ii `research solved`.
  - `teorth/erdosproblems`, `data/problems.yaml`, entry 883: `status: open (last_update 2025-08-31)`, prize no.
  - A web search snippet of erdosproblems.com/883 gives the same wording, and it also gives the known result that the
    threshold forces all odd cycles of length ≤ cn for some c>0 [Erdős–Sárközy 1997, EJC 4(2) R8]. The snippet of that
    paper says that C_{2l+1} for l > n/6 is not forced. This is the reason the length bound is n/3+1.
* I found no publication that resolves Q1. As far as these sources show, Q1 is listed as **open**.

## 2. Comparison of Q1 with the Lean statement (`Defs.lean`, checked with pp.all)
| Item | Problem | Lean | OK? |
|---|---|---|---|
| Vertex set | A ⊆ {1,…,n} | `A ⊆ Finset.Icc 1 n` (Mathlib `Finset.Icc`, `Nat.instLocallyFiniteOrder`). 0 is excluded and 1 is allowed | yes |
| Threshold | \|A\| > ⌊n/2⌋+⌊n/3⌋−⌊n/6⌋ | `f n < A.card`, `f n = n/2+n/3-n/6` using `Nat.instDiv` (floor). The truncated subtraction never triggers, because n/2 ≥ n/6 | yes |
| f is the extremal count | #{k≤n : 2\|k or 3\|k} | checked equal for n ≤ 22 (brute.py). The identity holds in general by inclusion–exclusion | yes |
| Edge | distinct coprime integers | `Nat.Coprime` (gcd=1, core/Mathlib) between consecutive vertices. Distinctness comes from `Function.Injective` | yes |
| Cycle C_k | k distinct vertices, consecutive pairs adjacent, closing edge | injective `c : Fin k → ℕ`, values in A, `Coprime (c i) (c (finRotate k i))`. Mathlib `finRotate`: i ↦ i+1 mod k (checked `finRotate 3 2 = 0`). For k = 2m+1 ≥ 3 this is exactly a k-cycle subgraph (not necessarily induced, which matches "contains") | yes |
| Lengths | all odd l with 3 ≤ l ≤ n/3+1 (real) | l = 2m+1 with 1 ≤ m ≤ n/6 (ℕ floor). 2m+1 ≤ n/3+1 ⇔ 6m ≤ n ⇔ m ≤ ⌊n/6⌋. This is also equal to the formal-conjectures version `l ≤ n/3+1` in ℕ | yes, exact |
| Quantifiers | for all n and A, all such cycles | ∀ n ∀ A ∀ m. No "n sufficiently large" and no constant c | yes. It is the full strength |
| Small n | n<6: no admissible length (3 > n/3+1) | n/6 = 0, so the statement is vacuous there too | consistent |

`example : Erdos883.MainConjecture = (unfolded explicit statement) := rfl` is accepted. The explicit restatement
`erdos883_explicit` (root namespace, copied from `lean/Erdos883Explicit.lean` into `Audit.lean`) typechecks against
`Erdos883.erdos883`. In the pp.all output every constant is the genuine one: `Nat.Coprime`, `Finset.Icc`, `finRotate`
(Mathlib, `Mathlib/Logic/Equiv/Fin/Rotate.lean:27`), `Finset.card`, `Nat.instDiv`, `Function.Injective`, and the
Finset `LE` (subset) instance. Only `Erdos883.f` and `Erdos883.HasCycle` are project definitions, and their bodies are shown
in pp.all above. The Mathlib checkout is the clean git rev `fc4f59e5` (`git status` is empty). A grep of the project
found no `axiom`, `native_decide`, `implemented_by` or `extern` in the code (it appears only in comments).

Discrepancies: **none found** for Q1. One cosmetic note: the docstring in `Defs.lean` still says
"statement only, not proved here", which is a stale comment. It has no effect on the statement.

## 3. Non-vacuity and sharpness (`brute.py`, output in `brute_out.txt`)
* For n ≤ 22, E = {k ≤ n : 2|k or 3|k} has |E| = f(n), and its coprime graph is bipartite (no odd cycles). So the
  hypothesis `f n < card` cannot be weakened to ≤ once n ≥ 6.
* For n ≤ 22, every A ⊆ [1,n] with |A| = f(n)+1 contains C_{2m+1} for all 1 ≤ m ≤ ⌊n/6⌋. Checked exhaustively; supersets
  follow by monotonicity. There are 0 counterexamples, which agrees with the theorem.
* The hypotheses are satisfiable for every n (|Icc 1 n| = n > f(n) for n ≥ 1), and n/6 grows without bound, so the
  statement is not vacuous for large n.
* Small Lean sanity checks pass: `HasCycle {1,2,3} 3` and `¬HasCycle {2,4,6} 3`.

## 4. Coverage
* **Q1 (open, the main question): fully covered**, in its exact strongest form.
* **Q2 (K(1,ℓ,ℓ) for every fixed ℓ, n large; solved by Sárközy 1999): not covered.** No statement about it exists in Lean.
* The weaker Erdős–Sárközy result (lengths ≤ cn) is implied by Q1.

## Evidence files
`Audit.lean` with `audit_out.txt` (Lean run with `lake env lean`, 7m47s, exit 0, no errors), `brute.py` with
`brute_out.txt`, and `dl/fc883.lean` and `dl/problems.yaml` (mirrors of the problem text and its status).
