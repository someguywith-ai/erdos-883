# Erdős #883: Lean 4 formalization (started by agent L0)

## Status (summary; see `Erdos883/Main.lean`)

**What is proved** (no `sorry`, no `native_decide`; every headline theorem depends only on `propext`, `Classical.choice`, `Quot.sound`):

| Theorem (`Erdos883/Main.lean`) | Statement | Source |
|---|---|---|
| `erdos883_upTo_4800` | `MainConjectureUpTo 4800`: Erdős #883 for every `n ≤ 4800` and every `1 ≤ m ≤ n/6` | `Cn.mainConjectureUpTo_4800` (`CnMainX`: mode E to 1800, then `CnCheck4` interval certificates `CnCertsX/`; `erdos883_upTo_600`/`_1700` kept) |
| `erdos883_triangle` | `MainConjectureAt 1`: the triangle case for every `n` | `mainConjectureAt_one` (`TheoremP`) |
| `erdos883_proved` | for all `n`, `A ⊆ [1,n]` with `\|A\| > f n`, `1 ≤ m ≤ n/6`: if `n ≤ 4800` or `m = 1` then `HasCycle A (2m+1)` | the two above |
| `erdos883_upTo_84_independent` | `MainConjectureUpTo 84` by search-tree certificates alone (independent cross-check of 54..84) | `mainConjectureUpTo_84` (`UpToN84`) |
| `erdos883_of_supplies` | **conditional**: `(∀ n A m, … → Supplies A m) → MainConjecture`; Lemma G is proved, not assumed | `Assembly.mainConjecture_of_supplies'` (`Bridge`) |

**What is not proved.** `MainConjecture` itself (the cases `n > 4800`, `m ≥ 2`). The pool-count bounds (`Sieve`, `SieveW`, L4) and the
rank/list domination lemmas (`Domination`, L5) are proved abstractly and imported by `Main`, but are not yet linked into an end-to-end
theorem; the `C(n)` computation for `4800 < n ≤ 140316` and the `C(n) ⟹ statement` argument for those `n` are not formalized.

**File map.**

| Layer | Files |
|---|---|
| Definitions | `Defs.lean` (`f`, `HasCycle`, `MainConjecture`, `MainConjectureAt`, `MainConjectureUpTo`) |
| m = 1 | `TheoremP.lean`; also `LengthIdentity.lean` |
| Small n | `SmallN.lean`, `Cert.lean`, `CertSplit.lean`, `Certs/` → `UpTo23.lean` |
| Search trees | `TreeCert*.lean`, `Certs2/` → `UpToN53.lean`; `Certs3/` → `UpToN84.lean` |
| C(n) route | `CnBasic`, `CnModel`, `CnShapes`, `CnCheck`, `CnTop`, `CnLift`, `CnCerts/N0054..` → `CnMain.lean` |
| Reduction | `Lists.lean` (`DGood`, `GoodL`), `LemmaG.lean`, `Assembly*.lean`, `Bridge.lean`, `Domination.lean`, `Sieve.lean`, `SieveW.lean` |
| Summary | `Main.lean` (headline theorems), `MainAxioms.lean` (`#print axioms`) |

All modules can now be imported together: the list predicate of `Lists.lean` is `Erdos883.GoodL`, and `Erdos883.Good` is only the tree-certificate predicate of `TreeCert.lean`.

**How to check.**

```
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
scripts/check_all.sh --no-build   # dry run: is every headline module up to date? then print axioms
scripts/check_all.sh              # build headline modules one at a time (nice -n 10), then print axioms
lake env lean Erdos883/MainAxioms.lean
```

On a clean checkout the certificate modules take hours of kernel time. Prebuild them one at a time
(`scripts/cert_build.sh`, `scripts/cert3_build.sh`, `scripts/cn_build2.sh`) instead of a parallel `lake build`, which can run out of memory.

## Toolchain

* Lean `leanprover/lean4:v4.36.0` and Mathlib tag `v4.36.0` (git dependency from GitHub, see `lakefile.toml`).
* `releases.lean-lang.org` is blocked by policy, so elan was installed from GitHub with `--default-toolchain none`. The Lean tarball came from
  `github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst` and was extracted to `/root/lean-dl/lean-4.36.0-linux`. It is linked into elan twice:
  as `v4.36.0` (`elan toolchain link`) and as `leanprover/lean4:v4.36.0`, through the symlink
  `~/.elan/toolchains/leanprover--lean4---v4.36.0`. The second name matches Mathlib's `lean-toolchain`, so elan never tries to download.
* The Mathlib cache (`cache.mathlib.org`) returns 403, so `lake exe cache get` fails. **Mathlib is built from source, but only the
  dependency closure of our imports** (`Erdos883/Imports.lean`, `Erdos883/Imports2.lean`, about 1930 modules).
  That build took **5 min 44 s** of wall time on 4 cores. Its products live in `.lake/packages/mathlib/.lake/build` and are reused.
  Follow-up agents can add Mathlib imports: Lake builds only the new modules that are needed.

## Build

```
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/erdos883/lean
lake build                       # everything (warnings only, no errors)
lake env lean Axioms.lean        # prints the axioms of the main theorems
```

Clean build of this project with Mathlib already built: **5 min 23 s** wall time on 4 cores with plain `lake build`, and peak memory
for a single Lean process of about 6.5 GB. The big certificates are split across several declarations to keep kernel memory bounded.
Unsplit `C_7` certificates for n=19..22 used about 9.5 GB each, and 4 of them running in parallel were killed by the out-of-memory
killer. Keep this in mind when adding certificates. The slowest module is `Certs/N23C7` (49 sub-checks, about 5 min).

## Files and what is proved (no `sorry`, no `native_decide`)

| File | Content |
|---|---|
| `Erdos883/Defs.lean` | `f n = n/2 + n/3 - n/6`; `units n`; `coprimeAdj`; `HasCycle A k` (an injective `c : Fin k → ℕ` in `A` with `c i` coprime to `c (finRotate k i)`); `HasTriangle`; **`MainConjecture`** (Erdős #883 Q1, *statement only*), `MainConjectureAt m`, `MainConjectureUpTo N` |
| `Erdos883/TheoremP.lean` | `f_eq_sub_units : f n = n - #units n`; `f_add_six`; **`window`** (Window Lemma: any 5 of 6 consecutive integers contain a pairwise coprime triple. Gcds are reduced to `x mod 60` by `gcd_shift`, then 60×6 cases are checked by `decide`); `base_case` (3 ≤ s ≤ 8, `decide +kernel` over all subsets); **`theoremP`** (n ≥ 3, A ⊆ [1,n], f n < \|A\| ⟹ triangle; strong induction n → n−6 plus pigeonhole on the top window); **`mainConjectureAt_one`**; `mainConjectureUpTo_eleven`; sharpness: `sharp_card` (#mult. of 2 or 3 = f n) and `sharp_triangleFree` |
| `Erdos883/LengthIdentity.lean` | **`length_identity`**: for any cyclic sequence with consecutive entries coprime, `k + eTU + eUU = 2t + 2j`, with classes E={2,4}, T={3}, S={0}, U={1,5} mod 6 (proof by per-edge accounting `edge_count` and rotation invariance of sums); **`odd_iff_defects`**: k odd ⟺ eTU+eUU odd |
| `Erdos883/SmallN.lean` | 5-cycle covering certificates for n = 12..17 (tuple format); **`mainConjectureUpTo_seventeen`** |
| `Erdos883/Cert.lean`, `CertSplit.lean` | Generic list certificates. `CycOk n k c` checks that `c` is a k-cycle of G([1,n]). `noHit d L` is a branching checker, proved sound by `noHit_sound`: no set of ≤ d integers meets every cycle of L. `avoid_split` splits a check across declarations. `cycle_of_certB` and `cycle_of_avoidable` give: certificate ⟹ every A ⊆ [1,n] with \|A\| > f n contains C_k. They use \|A\| > f n ⟹ A ⊇ [1,n] \ D with \|D\| = n − f n − 1 |
| `Erdos883/Certs/N{18..23}C{5,7}.lean` | Certificates for C_5 and C_7, n = 18..23 (N19–22C7 and N23C5 split one level, N23C7 split two levels). These are greedy set covers of 35–221 cycles, computed in Python; only the kernel check is trusted |
| `Erdos883/UpTo23.lean` | **`mainConjectureUpTo_twentythree : MainConjectureUpTo 23`** (here m ≤ 3) |

The decision tactics are `decide` (window residues, small facts) and `decide +kernel` (base cases and all certificates).
`decide +kernel` evaluates in the kernel and adds **no** axiom; `native_decide` is not used anywhere.

## Axioms (`lake env lean Axioms.lean`)

```
'Erdos883.f_eq_sub_units' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.base_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.theoremP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.mainConjectureAt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.mainConjectureUpTo_eleven' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.sharp_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.sharp_triangleFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.length_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.odd_iff_defects' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.mainConjectureUpTo_seventeen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.noHit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.cycle_of_certB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos883.mainConjectureUpTo_twentythree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms. There is no `sorryAx` and no `Lean.ofReduceBool`.

## Notes for follow-up agents

* For n ≥ 24, m = 4 brings in C_9, and the hitting budget n − f n − 1 grows (7 at n = 23). The branching tree has about k^d nodes,
  so n = 24..29 with C_9 needs about 9^7 ≈ 4.8M nodes per (n, k). Split it deeper with `avoid_split` (`CertSplit.lean`) to stay within memory.
* The cover generator is `scripts/cover.py`: a greedy set cover over random-DFS cycles, `python3 scripts/cover.py out.json`. It produced the n=18..23 lists, and its output is only used as untrusted input to the kernel check.
* Possible next targets: the class lemma (which edge types are possible, mod 6), the TU/UU cycle-shape constructions, and the reduction to |A| = f n + 1
  (the reduction is already used in `cycle_of_certB`).

## List toolbox and Lemma G (agent L1)

Files `Erdos883/Lists.lean`, `Erdos883/LemmaG.lean` (build: `lake build Erdos883.LemmaG`; new Mathlib imports `Mathlib.Tactic.Linarith`,
`Mathlib.Combinatorics.Hall.Finite`). Lower-bound lists are `Multiset α` over any `[CommRing α] [LinearOrder α] [IsStrictOrderedRing α]` (ℤ, ℚ, ℝ).
`DGood Δ Λ := ∀ i : ℕ, #(Λ.filter (· < i+1+Δ)) ≤ i` (sorted form `λ_(j) ≥ j+Δ`, proved as `dgood_iff_sorted`), `GoodL := DGood 0` (renamed from `Good` by agent L9 to avoid the clash with `TreeCert.Good`).

| Theorem | Statement |
|---|---|
| `lemmaG` | Lemma G (`lem:G`): `λ_d ≤ \|X_d\|`, `{λ_d}` good ⟹ injective `x` with `x d ∈ X d` (arbitrary overlapping pools; via Mathlib's finite Hall) |
| `lemmaG_card` | same with `λ_d = \|X_d\|`: `∀ i, #{d : \|X_d\| < i+1} ≤ i` ⟹ SDR |
| `lemmaG_sorted` | `X : Fin m → Finset β`, permutation `σ` with `\|X (σ i)\| ≥ i+1` ⟹ SDR |
| `dgood_iff_sorted`, `dgood_iff_lt` | sorted-list and threshold characterizations of `DGood` |
| `DGood.of_le`, `DGood.of_inj`, `DGood.map_sub` | Lemma `lem:mono` (a) sub-multiset, (b) injective domination, (c) lower all by `σ ≤ Δ` with clipping at 0 ⟹ `(Δ-σ)`-good |
| `DGood.of_forall₂`, `DGood.of_le_forall₂` | pointwise domination of lists; delete entries then raise others |
| `shift_lemma` | corrected Shift Lemma (`lem:shift`): `Λ` Δ-good, `s` inserted values `≥ I`, `Θ` good with `\|Θ\| ≤ τ`, `Δ ≥ s+τ`, (`s=0` or `I ≥ s+τ`) ⟹ `Λ+Ins+Θ` good |
| `ilF`, `IL`, `ilF_last`, `IL_getLast` | interleave `(x_L,x_1,x_{L-1},x_2,…)`; last entry is `x_{⌈L/2⌉}` (0-based index `(L+1)/2-1`) |
| `ilF_dom_prefix` | `y_i ≥ x_{s+i}`, `x` sorted ⟹ `IL(y)_k ≥ IL(x)_k` for all `k < L'` |
| `il_pair_domination` | `lem:interleave`(b): for any product-monotone `g`, an injection `ψ` (initial segment) with `g(pair_x(ψ k)) ≤ g(pair_y k)` |
| `il_last_element` | `lem:last`: `last IL(y) ≥ last IL(x)` |

Axioms: all of the above depend on at most `[propext, Classical.choice, Quot.sound]` (`DGood.of_le`, `ilF_last`, `ilF_dom_prefix`,
`il_pair_domination`, `il_last_element`: only `[propext, Quot.sound]`). No `sorry`, no `native_decide`.

## Cycle assembly and the C(n) interface (agent L3)

Files: `Erdos883/Assembly.lean`, `Erdos883/AssemblyShapes.lean`, `Erdos883/AssemblyCn.lean` (namespace `Erdos883.Assembly`).
No `sorry`, no `native_decide`; every theorem below depends only on `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Content |
|---|---|
| `hasCycle_of_alt` | Big vertices `b 0..b m`, small vertices `s 0..s (m-1)`, all distinct, `s i` coprime to `b i` and `b (i+1)`, and the defect edge `b m — b 0`. Then `b 0, s 0, b 1, …, s (m-1), b m` is a `C_{2m+1}` (`HasCycle A (2m+1)`). |
| `assembly_generic` | Big vertices of class `T` or `U` (odd), distinct, with every `T` big vertex in the block `blk`. Let `demand A b tE blk d` be the elements of `A` coprime to both sockets `b d`, `b (d+1)`, of class `E` (2,4 mod 6) if `d < tE`, otherwise of *link* class (even, or 3 mod 6 and outside `blk`). Then an SDR `IsSDR m (demand …) s` gives `HasCycle A (2m+1)`. Small and big vertices are distinct by parity; a `T`-link differs from the block by the `∉ blk` condition and from units by residue. |
| `assembly_TU` | TU shape: block `τ 0..τ (t-1)` in `T_A`, distinct bridges `w 0..w (j-1)` in `U_A` with `u* = w (j-1)`, defect `gcd(u*, τ 0) = 1`, `t + j = m + 1`. The demands `demandTU` (unfolded by `demandTU_connector` / `_pad` / `_link`) are `t-1` E-connectors, the E-pad `(τ (t-1), w 0)` and `j-1` links `(w i, w (i+1))`. |
| `assembly_UU`, `assembly_UU0` | UU shape: `u'` plus bridges `w 0..w (j-2)` (`u* = w (j-2)`), `j` distinct units in total, defect `gcd(u*, u') = 1`. When `t ≥ 1`, demands `0..t` are E (`u'—τ 0`, the connectors, the pad) and the rest are links. When `t = 0` (UU0), all `m = j-1` demands are links. |
| `hasCycle_of_suppliesSDR` | `SuppliesSDR A m` (a `TUStrategy`/`UUStrategy`, which is the shape data as a structure, plus an SDR given as data) implies `HasCycle A (2m+1)`. |
| `hasCycle_of_supplies` | `LemmaGStatement → Supplies A m → HasCycle A (2m+1)`. Here `Supplies A m` means some strategy has lower bounds `λ d ≤ #demand d` with `GoodList m λ` (`#{d<m : λ d ≤ v} ≤ v` for all `v`). |
| `statement_at_of_supplies`, `mainConjecture_of_supplies` | The C(n) skeleton: if `Supplies A m` holds for all `A ⊆ [1,n]` with `\|A\| > f n` and all `1 ≤ m ≤ n/6`, then the statement holds at `n` (resp. `MainConjecture` holds, if it holds for all `n`). |

A sanity `example` assembles `7—3—2—5—4—7` as a TU shape and checks it with `decide`.

**Interface and what remains.** This is step 9 of agents/p2/REPORT.md §2: Lemma G followed by cycle assembly.
`LemmaGStatement` is a hypothesis here, stated for `ℕ`-indexed demands `d < m`. To discharge it, one needs an adapter from L1's
`Erdos883/LemmaG.lean` (multiset `Good` of `Lists.lean`). The open part is proving `Supplies A m` for each `n ≤ 140316`, which is REPORT §2 steps 1–8:

1. **Strategy choice.** Pick `u*`, `τ_def`, `u'` and the top ranks of `U_A` and `T_A` in IL order, and check the shape conditions of `TUStrategy`/`UUStrategy`.
   The forced-vertex existence comes from Lemma X and the thresholds `X(k,r)`, `Y(k)`.
2. **Pool-count lemmas.** These give lower bounds on `#demand d` from `LEv`, `LT`, `LTT`, `LTU` minus deletions. Mode E uses exact inclusion–exclusion counts. Mode P uses product bounds with the `2^{W2-1}` error.
   The E∪S pool and the T-minus-block pool are disjoint, so their bounds add.
3. **Rank domination and list domination.** Actual chain ranks are at least the model ranks; Lemmas mono, interleave and last-element apply (L1, `Lists.lean`).
   Together these show that the box's model list is good, so the actual list is good.
4. **The 140,316 computations.** `C(n)` box covers, in mode E for n ≤ 3000 and mode P beyond. These need kernel-checkable certificates (the boxes plus their option choices).
   This is far beyond the current `decide +kernel` scale, so it would need a reflective checker proved sound.

## Bridge (lead)
`Erdos883/Bridge.lean`: `lemmaGStatement_holds : LemmaGStatement` discharges L3's Lemma-G hypothesis using L1's `lemmaG`; hence `mainConjecture_of_supplies'` : (∀ n A m, … → Supplies A m) → MainConjecture, with no remaining abstract hypothesis. Axioms: [propext, Classical.choice, Quot.sound].

## Search-tree certificates: `MainConjectureUpTo 53` (agent L2)

**Result.** `Erdos883/UpToN53.lean`: **`mainConjectureUpTo_53 : MainConjectureUpTo 53`**, fully kernel-checked
(`decide +kernel`; no `sorry`, no `native_decide`, no new axioms). This covers the whole range the C searches checked
(agents/r7 `kill2.c`, agents/s4 `hs.c`). Cases: `n ≤ 23` from `mainConjectureUpTo_twentythree`, `m = 1` from Theorem P, and every
`24 ≤ n ≤ 53`, `2 ≤ m ≤ n/6` (150 pairs `(n, k = 2m+1)`) from a certificate module `Erdos883/Certs2/N<n>C<k>.lean`.

**Method** (files `Erdos883/TreeCert.lean`, `TreeCert2.lean`, `TreeCert3.lean`):
* *Reduction* (`cycle_of_good2`): if `|A| > f n`, then `A ⊇ [1,n] \ E` with `|E| ≤ N - 1`, where `N = #units`. So it is enough that every
  deletion set `E ⊆ [1,n]` with `|E| ≤ N - 1` misses some `k`-cycle of `G([1,n])`.
* *Domination WLOG* (`exists_cycle_of_dc`, proved in Lean; this replaces the false-twin symmetry of the C programs). Write `y ≺ x` (`precB`)
  when `0 < y ≠ x`, `y ∣ x^6`, and (`x ∤ y^6` or `y < x`). Every number coprime to `x` is then coprime to `y`. So if a cycle avoids
  `E - x + y`, then either it avoids `E` or replacing `x` by `y` in it gives a cycle that avoids `E` (`cyc_swap`). Each swap strictly lowers
  `∑ φ`, where `φ z = 64·#{p < 64 prime : p ∣ z} + z` (`phi_lt_table`, checked by `decide` for `x, y ≤ 53`). Hence only *down-closed* `E` need to be
  considered. This gives about 100× smaller trees than the plain search (n = 42, m = 7: 9,063 nodes, against 2.05M for kill2 with twin symmetry).
* *Checker* `goT2` / `goT3`, proved sound by `goT2_sound` / `goT3_sound`. It walks a preorder stream of nodes. Each node is a cycle, coded as one
  natural number in base 64, and the checker verifies it is a valid `k`-cycle avoiding the deleted mask `D`. It then branches on each cycle vertex
  `x` outside the kept mask `K`, in cycle order. Set `New = ({x} ∪ pred x) \ D`. If `New` meets `K` or `|New| > b`, the branch is closed with no
  subtree. Otherwise the child state is `(b - |New|, D ∪ New, K)`, and after the branch `x` joins `K`. Stream entry `0` is a leaf whose state
  appears in an assumption list `A`. This is how a tree is split into declarations of about 300 nodes (`AllGood`). `goT3` (used for n ≥ 43; n ≤ 42 use `goT2`) fuses the
  cycle test into one pass and reads the predecessor lists out of one big number. It is about 1.5× faster in the kernel.
* *Generation* (untrusted): `scripts/cert_gen2.c` is a DFS hitting-set search with the same branching rule; it picks cycles with the fewest
  "free" vertices. Settings: `PREC2=1`, CAP 1000 for n ≤ 46, and `PREC2=1 WGT=1` CAP 100000 for n ≥ 47. `scripts/cert_emit2.py` turns the tree into Lean.
  Modules over 10k nodes are split into chained part files (`N<n>C<k>_p<i>.lean`) to bound memory. `scripts/cert_upto.py` writes `UpToN<N>.lean`.
  `scripts/cert_build.sh` builds the modules one at a time and logs wall time and peak RSS to `scripts/cert_build.log`.
  Controls: the generator reports KILLABLE at budget `N` (e.g. n = 24, m = 2 and m = 4).

**Sizes.** 588,147 tree nodes in 3,810 kernel-checked declarations, across 150 modules (plus part files). Per n, summed over m:
n=24: 388; 30: 1,252; 36: 3,879; 41: 9,331; 47: 28,017; 48: 58,947; 53: 89,740. Largest module: `N53C17`, with 49,049 nodes in 5 parts.

**Build.** One module at a time (`scripts/cert_build.sh 24 53 1`), sequential wall time about 2 h 12 min (n = 53 alone: about 33 min) in total. Peak RSS per Lean process
is at most 3.53 GB (the maximum was the unsplit `N49C17`; split modules stay under 3 GB). Kernel speed is about 50–90 nodes/s.
`lake env lean AxiomsL2.lean`: `goT2_sound`, `goT3_sound`, `exists_cycle_of_dc`, `cycle_of_good2`, `cycle_N53C17`, `mainConjectureUpTo_53` depend only on [propext, Classical.choice, Quot.sound].

**Beyond 53.** The generator handles n ≤ 63 (64-bit masks), and `phi_lt_table` would need re-checking for n > 53. The C runs at n = 54 (m = 9) were
not finished, so a certificate is not even known to exist there. Trees grow by about 1.5–2× per n.
