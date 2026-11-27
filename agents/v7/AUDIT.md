# V7 audit of `Erdos883.mainConjecture_of_certs` (2026-11-24)

Scope: `lean/Erdos883/AsymBoxT10.lean` claims
`mainConjecture_of_certs : Asym.BoxCertificates → Mid.MidBoxCerts → Mid.MidStripCerts → Mid.MidSmallKCerts → MainConjecture`.
AsymBoxT10 / MidFinal were NOT rebuilt (MidFinal.olean, Nov 23, is older than the rebuilt Main.olean).
Instead V7 re-elaborated the identical term in a scratch file
(`V7Check.lean`: imports AsymBoxT9, AsymZ2Final, MidMain, MidSoundB7, MidSoundS8, MidSoundK, Main;
`V7.mcc` := `Mid.mainConjecture_of_open erdos883_upTo_4800 AsymZ2.regimeSmallKappa_holds AsymZ2.regimeStrip_holds hAc AsymBoxG.boxSound_holds hBC MidSound.midBoxSound hSC MidSound.midStripSound hKC MidSound.midSmallKSound`,
i.e. exactly `erdos883_of_open` unfolded). It type-checked against the current oleans.

## Item 1 — Faithfulness of Defs.lean: PASS
* `f n = n/2 + n/3 - n/6` (ℕ floor division; truncated subtraction harmless since n/6 ≤ n/2).
* `HasCycle A k`: injective `c : Fin k → ℕ`, values in `A`, `Nat.Coprime (c i) (c (finRotate k i))`.
  For k = 2m+1 ≥ 3 this is exactly a k-cycle in the coprime graph (injectivity gives distinct vertices,
  so the coprime-1 self-loop issue cannot arise; finRotate is i ↦ i+1 mod k).
* `MainConjecture : ∀ n A, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n/6 → HasCycle A (2m+1)`.
  Problem text (docs/erdos883_full.tex l.160–166): "|A| > f(n) ⇒ G(A) contains every odd cycle of length ≤ n/3+1";
  2m+1 ≤ n/3+1 ⟺ m ≤ n/6 ⟺ m ≤ ⌊n/6⌋ for integer m. No off-by-one; graph = coprime pairs of distinct elements.
* No shadowing: Defs imports only Imports2 → Imports, which import only Mathlib (checked), so
  `Nat.Coprime`, `Finset.Icc`, `finRotate` are Mathlib's. The `MainConjecture` in the final type is `Erdos883.MainConjecture`.
* Note: f's definition is not vacuous (sharpness: A0 = multiples of 2 or 3 has f(n) elements, bipartite).

## Item 3 — Axioms and forbidden constructs: PASS
`#print axioms` (V7Check run) — all `[propext, Classical.choice, Quot.sound]`:
V7.mcc (= mainConjecture_of_certs term), MidSound.midBoxSound, midStripSound, midSmallKSound,
AsymZ2.regimeSmallKappa_holds, AsymZ2.regimeStrip_holds, AsymBoxG.boxSound_holds,
erdos883_upTo_4800, Mid.mainConjecture_of_open. `#check` confirms their types are exactly
`Mid.MidBoxSound`, `Mid.MidStripSound`, `Mid.MidSmallKSound`, `Asym.RegimeSmallKappa`, `Asym.RegimeStrip`, `Asym.BoxSound`.
Grep of all `lean/Erdos883/**/*.lean`: no `sorry`, `native_decide`, `axiom`, `opaque`, `implemented_by`,
`extern`, `unsafe`, `@[csimp]`, `debug.skipKernelTC`, `macro`/`macro_rules`/`elab_rules`, `ofReduceBool`.
Only hand-written `Decidable` instances are `by unfold …; infer_instance` / `inferInstanceAs` (cannot affect
kernel soundness; a bad instance would merely make `decide` fail). No non-Mathlib, non-Erdos883 imports.
Since axioms are clean, kernel soundness is the only trust base for the reduction.

## Item 4 — Coverage of all n and m: PASS (machine-checked)
Because `V7.mcc` (the `mainConjecture_of_certs` term) has type exactly `Erdos883.MainConjecture` with clean
axioms, there can be no gap; reading confirms the split is the intended one:
* `Mid.midReduction_holds` (MidMain.lean): shrink A to |A'| = f(n)+1 (`exists_subset_card_eq`, monotonicity
  `hasCycle_mono'`); m = 1 by Theorem P (`mainConjectureAt_one`, all n); m ≥ 2: κ>2 → `caseK` (unconditional,
  explicit unit cycle); ρ_T>1 → `caseR` reduces to n' = 6⌊n/6⌋+2 non-boundary, which `nonBoundary_all` handles
  in whichever range n' falls; otherwise `nonBoundary_all`: n ≤ 4800 → `erdos883_upTo_4800`; n ≥ 81578 → `AsymTop`;
  4801 ≤ n < 81578 → small κ (120k<n) / `exists_box` (κ∈[1/20,2], ρ_T≤1 always lands in a `GridBox`) → strip / non-strip.
* `iv_cover`: [4801,81578) ⊆ ∪ of the 7 closed intervals of `ivs` (proved by omega; overlaps at 10000/16000/25000/50000 harmless).
* Asym side: `asymTop_of_remaining'` → `asymReduction_holds` (same split), `regimeBoundary_of` (caseK/caseR, proved),
  `regimeBox_holds_of` = `boxReduction_holds` + `plateauCover_holds` (PlateauOK + ZBoundAt for every n ≥ 81578 on
  5 plateaus, incl. the infinite tail via `plateauTail_holds`); BoxSound's hypotheses PlateauOK/ZBoundAt are thus discharged.

## Item 2 — Certificate Props: genuine, decidable, honestly tied; NOT all established yet
Honesty of constants (no free knobs that could trivialise soundness):
* Mid: interval constants `(N1,N2,e,W)` fixed in `ivs`; `IvConstsOK` (e ≥ 2^{ω5(ab)}, W ≥ ω5(a) on [1,N2]) is *proved*
  (`ivConsts_ok`); THR = (2^{max 5 W}+2)·u1 derived; `boxCheck` uses `slackPv K0` with fixed C0=6, RES=16, τ=0 plus `sideOK`.
  The model is existential but must satisfy `ModelValid`, which bounds it by the true ρ5 order statistics/counts at every
  n in the interval (so it cannot be chosen to inflate slack). `StripPasses`/`SmallkPasses` leave cell counts Mb, Mt, M
  existential — harmless because `midStripSound`/`midSmallKSound` are proved for *every* such choice.
* Asym: `BoxCertificates`/`BoxSound` quantify only over the fixed list `plateaus` with fixed `Consts` K1 (P1 defaults,
  ε=6.1e-6, τ=3.5e-5) and Ktail (ε=1e-4, τ=1e-3); no free `Box.Consts` fields (the V3 loophole is closed).
* Since all soundness Props are theorems, the only way the conditional could be "vacuous" is a *false* certificate Prop.
Truth / decidability evidence:
* All four are finite computations over ℚ/ℕ (bounded lists, `Option` builders, Bool checks); `ModelValid` is a ∀n
  statement but is discharged by the proved `twoSided_valid` lemma from finite tables.
* Mid interval 1 [4801,6544]: genuine kernel instance. `MidCerts/I04801All` built; `I = ⟨4801,6544,64,4⟩` = head of `ivs`
  (`mem_ivs` by decide); every row is `boxSegOK … = true := by decide +kernel`; V7 `#print axioms` of
  `I04801.boxCert/stripCert/smallkCert/valid` = [propext, Classical.choice, Quot.sound].
* Mid interval 2 [6545,10000]: `I06545All.olean` present (119/119 modules built) — not separately axiom-checked by V7.
* Mid interval 3: 86/119 modules built (in progress). Intervals 4–7: **no Lean modules generated yet**
  (`MidCerts/I16000*`, `I25000*`, `I33649*`, `I50000*` absent). Python evidence (agents/m1/out_*): all 7 intervals pass
  grid (min gap ≥ 20.03 demands), strip (FAIL=0) and small-κ (FAIL=0); but M1's Python uses the exact model and no
  Lean `sideOK`, so Lean truth for 3–7 is plausible, not established.
* `Asym.BoxCertificates`: **no kernel check exists**. Evidence: P1 exact-rational runs at 81578/187891/1113959/1616615
  (ALL BOXES PASS; min gaps 5.06, 564.5, 5496, 8451 demands) and L14's Ktail run at 7159295 (min gap 38858.6), all with
  matching e/THR; Lean transcription validated by `#eval` on ONE box only (agents/l14/box_eval2.out reproduces P1's
  12134933/2400000 exactly). V7 attempted a 5-box sampled `#eval` at plateau 1 — did not finish in 9 min (interpreter
  too slow), so no further transcription check. Plateau 1 margin is thin (5.06 demands; L14: flips sign at ε ≈ 6.1086e-6
  vs the hard-coded 6.1e-6) — fine for an exact check, but any transcription discrepancy would show up there first.
  STATE.md estimates 25–170 CPU-h and a VALS-literal infrastructure for kernel checking.

## Defects / risks, ranked
1. **(Major — status, not soundness)** `mainConjecture_of_certs` is sound but its hypotheses are not all proved:
   `Asym.BoxCertificates` has zero kernel coverage (Python + 1-box `#eval` only); `MidBoxCerts/MidStripCerts/MidSmallKCerts`
   are kernel-checked only for intervals 1–2, partially 3, and not even generated for 4–7. MainConjecture is therefore
   NOT yet proved in Lean; any claim otherwise is premature.
2. **(Medium)** Lean-vs-Python transcription of `Box.boxCertAt` validated on a single box; the tightest plateau (n0=81578,
   gap 5.06 demands) leaves little room for a transcription mismatch. Recommend a compiled (not interpreted) full
   evaluation of `boxCertAt` for all 5 plateaus before investing CPU-hours in kernel checking.
3. **(Minor)** `AsymBoxT10.lean` was never built; `MidFinal.olean` (Nov 23 20:39) is older than the rebuilt `Main.olean`
   (Nov 24 22:31), so a `lake build Erdos883.AsymBoxT10` is still needed for the official artefact. V7's re-elaboration
   of the identical term against current oleans type-checks with standard axioms, so no failure is expected.
4. **(Minor, docs)** Stale text: Main.lean docstring ("MainConjecture … not proved", "C(n) for 4800<n≤140316 not
   formalized"), STATE.md l.417/428/433 (interval-2 memcap kills — interval 2 is now built).
5. **(Process note)** Importing the full chain (Main + CnMainX + soundness) peaks at ~5 GB RSS (mostly mmapped oleans);
   V7's one such run exceeded the 2.5 GB budget. The I04801All-only axiom check peaked at 1.9 GB.

## Verdict
1 PASS · 2 genuine/honest but incomplete (Mid 1–2 proved, 3 partial, 4–7 and Asym box unproved) · 3 PASS · 4 PASS.
