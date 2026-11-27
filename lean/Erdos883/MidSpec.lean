import Erdos883.MidBox
import Erdos883.AsymSpec

/-!
# Specification of the mid-range certificate (`4801 ≤ n < 81578`) — F1

Definitions and propositions only: **no proofs and no axioms in this file.** The argument is
M1's (`agents/m1/m1_lower_n0.tex`, audited by V4/V5): P1's explicit box certificate, evaluated with
an *interval-exact* model of the socket values `ρ(x)` that is valid simultaneously for all `n` of
an interval `[N₁, N₂]` (M1's Lemma "validity of the interval model"), plus Cell-Lemma versions of
the strip and small-`κ` regimes. Which pieces are proved is recorded in `MidMain.lean`.

Design (lessons of V3's `BoxSound` finding): no free constants. Every constant is tied to an
interval `I ∈ ivs` (`N₁, N₂, e = 2^{W₂(N₂)}, W`), the honesty of `e` and `W` is the proposition
`IvConstsOK` (proved in `MidMain.lean`), and the certificate checks of `MidBox.lean` are fixed
computable functions of `I` and of a model. The model is abstract: the soundness propositions
hold for **every** model satisfying `ModelValid` (which pins it below the true order statistics
and above the true masses at every `n ∈ [N₁, N₂]`), and the certificate propositions assert that
**some** valid model passes. A model cannot be chosen to make the slack trivial: it is bounded
by reality.

Contents.
* §0 the target `MidTop`, interval cover;
* §1 honesty of the interval constants (`IvConstsOK`);
* §2 the model interface `ModelValid`;
* §3 the certificate propositions (`MidBoxCerts`, `MidStripCerts`, `MidSmallKCerts`) — pure
     computations (kernel checks, F1);
* §4 the soundness propositions (`MidBoxSound`, `MidStripSound`, `MidSmallKSound`) — the hand
     proof (F2: Cell + Shift Lemma; F3: instance → model link);
* §5 the regimes and the reduction.
-/

namespace Erdos883.Mid

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym

/-! ## 0. The target -/

/-- Lower end of the mid range. -/
def NStar : ℕ := 4801

/-- **Top-level target of the mid range**: the statement at every `n ∈ [4801, 81578)`. -/
def MidTop : Prop := ∀ n : ℕ, NStar ≤ n → n < n0 → StatementAt n

/-- `n` lies in the interval `I`. -/
def InIv (I : Iv) (n : ℕ) : Prop := I.N1 ≤ n ∧ n ≤ I.N2

/-! ## 1. Honesty of the interval constants -/

/-- `e ≥ 2^{ω₅(ab)}` for all `a, b ∈ [1, N₂]` (inclusion–exclusion error of the pool counts) and
`ω₅(a) ≤ W` for all `a ∈ [1, N₂]`. Since `W₂` and `W` are nondecreasing, these hold at every
`n ≤ N₂`. -/
def IvConstsOK (I : Iv) : Prop :=
  (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a ≤ I.N2 → b ≤ I.N2 → 2 ^ omega5 (a * b) ≤ I.e) ∧
  (∀ a : ℕ, a ≠ 0 → a ≤ I.N2 → omega5 a ≤ I.W)

/-! ## 2. The model interface -/

/-- **Validity of a model on an interval** (count form of M1's Lemma "validity of the interval
model"). Quantiles are nonnegative and nondecreasing, and for every `n ∈ [N₁, N₂]`, `q = n/6`:
* (a) at most `⌈s q⌉ - 1` (and `0` if `s q ≤ 1`) elements of the class have `ρ < Q(s)`;
  equivalently every element of rank `R ≥ max(1, s q)` in the ascending `ρ`-order has
  `ρ ≥ Q(s)` (vacuous when there is no such rank);
* (b) the number of elements with `ρ < y` is at most `q · F(y)`. -/
def ModelValid (I : Iv) (mdl : Model) : Prop :=
  (∀ s, 0 ≤ mdl.QU s) ∧ Monotone mdl.QU ∧ (∀ s, 0 ≤ mdl.QT s) ∧ Monotone mdl.QT ∧
  ∀ n : ℕ, InIv I n →
    (∀ s, (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < mdl.QU s} : ℚ) < max 1 (s * ((n : ℚ) / 6))) ∧
    (∀ s, (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < mdl.QT s} : ℚ) < max 1 (s * ((n : ℚ) / 6))) ∧
    (∀ y, (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * mdl.FU y) ∧
    (∀ y, (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * mdl.FT y)

/-- M1's two-sided model built from the **exact** sorted `ρ` lists at `N₁` and `N₂` is valid
(M1's Lemma "validity", exact form). Stated for reference; the certificates use kernel-checked
lower-bound tables instead (see `MidModel.lean`), for which validity is proved. -/
def sortedRho (N : ℕ) (isU : Bool) : List ℚ :=
  (((List.range (N + 1)).filter fun x =>
      decide (1 ≤ x) && (if isU then (x % 6 == 1 || x % 6 == 5) else x % 6 == 3)).map rho5).mergeSort

/-- Order statistics of an explicit sorted list. -/
def osOfList (l : List ℚ) : OrdStat := ⟨l.length, fun i => l.getD i 0, fun y => (l.filter (· < y)).length⟩

/-- M1's exact interval model of `I`. -/
def exactModel (I : Iv) : Model :=
  twoSided I (osOfList (sortedRho I.N1 true)) (osOfList (sortedRho I.N2 true))
    (osOfList (sortedRho I.N1 false)) (osOfList (sortedRho I.N2 false))

/-- M1's Lemma "validity of the interval model" for the exact model. -/
def ExactModelValid : Prop := ∀ I ∈ ivs, ModelValid I (exactModel I)

/-! ## 3. The certificates (pure computations) -/

/-- One non-strip grid box passes: some `M ∈ Ms` and some option build a Hall list with
certified slack `G_pv ≥ 0` (P1's `slackPv`, `C0 = 6`, `RES = 16`, `τ = 0`, `u = u₁`,
`e = 2^{W₂(N₂)}`, `THR = 34 u₁`) satisfying the tight-option side condition. -/
def BoxPasses (I : Iv) (mdl : Model) (ia ib ic : ℕ) : Prop :=
  ∃ M ∈ Ms, ∃ opt ∈ Box.options, boxCheck I mdl ia ib ic M opt = true

/-- **Box certificates**: on every interval, some valid model passes every non-strip grid box
(`12,161` boxes per interval; M1's `out_grid_*.json`). -/
def MidBoxCerts : Prop :=
  ∀ I ∈ ivs, ∃ mdl, ModelValid I mdl ∧
    ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic

/-- **Strip certificates**: on every interval, some valid model passes the `1,045` strip
sub-boxes (`StripPasses` for the 19 strip boxes `(ia, ia, 19)`, `1 ≤ ia ≤ 19`). -/
def MidStripCerts : Prop :=
  ∀ I ∈ ivs, ∃ mdl, ModelValid I mdl ∧ ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia

/-- **Small-`κ` certificates**: on every interval, some valid model passes conditions (i)–(iii)
on the ten sub-boxes of `ρ_T ∈ [0, 1/20)`. -/
def MidSmallKCerts : Prop := ∀ I ∈ ivs, ∃ mdl, ModelValid I mdl ∧ SmallkPasses I mdl

/-! ## 4. Soundness (the hand proof; targets of F2/F3) -/

/-- **Soundness of the box certificate on an interval** (M1 Lemma "one evaluation covers the
interval" = P1's Uniform Lemma with `u₁ ≥ u`, `e ≥ e(n)`, `THR ≥ THR(n)`, plus the whole
inherited chain: Domination (R1, `cert = ρ`), rank shift `SH = 4u₁` / Lemma X (R2), Prop 9.2
defect partners (pool lemma, `THR`), S2 box cover M1–M5 and tight-option rule (`RES = 16`,
side condition), U3 Cell Lemma (window condition `ℓ ≥ (M+2)u₁` enforced by `NMIN`), Shift
Lemma). For every interval, every valid model, every non-strip grid box that passes, and every
non-boundary instance (`κ ≤ 2`, `ρ_T ≤ 1`) in that box at any `n ∈ [N₁, N₂]`: `Supplies A m`. -/
def MidBoxSound : Prop :=
  ∀ I ∈ ivs, IvConstsOK I → ∀ mdl, ModelValid I mdl →
    ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic →
      ∀ n, InIv I n → ∀ A m, Inst n A m → 3 * kA A ≤ n → 6 * Rr n A ≤ n →
        InBox n A m ia ib ic → Supplies A m

/-- **Soundness of the strip certificate** (M1 Proposition "strip certificate": O3's strategy
`j = min(k, m+1)`, oversized top-anchored windows (U3 Step 0), Cell Lemma; the Shift Lemma for
blocks with `t ≤ 2`). -/
def MidStripSound : Prop :=
  ∀ I ∈ ivs, IvConstsOK I → ∀ mdl, ModelValid I mdl →
    ∀ ia ib ic, GridBox ia ib ic → StripBox ia ib ic → StripPasses I mdl ia →
      ∀ n, InIv I n → ∀ A m, Inst n A m → 3 * kA A ≤ n → 6 * Rr n A ≤ n →
        InBox n A m ia ib ic → Supplies A m

/-- **Soundness of the small-`κ` certificate** (M1 Proposition "small-κ certificate": S1's
strategy, bulk Cell Lemma on the `T`-window, Shift Lemma with (i), (ii); defect partner by (iii)
and the pool lemma). -/
def MidSmallKSound : Prop :=
  ∀ I ∈ ivs, IvConstsOK I → ∀ mdl, ModelValid I mdl → SmallkPasses I mdl →
    ∀ n, InIv I n → ∀ A m, Inst n A m → 120 * kA A < n → Supplies A m

/-! ## 5. Regimes and the reduction -/

/-- Small `κ` on the mid range. -/
def MidRegimeSmallKappa : Prop :=
  ∀ n, NStar ≤ n → n < n0 → ∀ A m, Inst n A m → 120 * kA A < n → HasCycle A (2 * m + 1)

/-- Strip boxes on the mid range (non-boundary instances). -/
def MidRegimeStrip : Prop :=
  ∀ n, NStar ≤ n → n < n0 → ∀ A m, Inst n A m → 3 * kA A ≤ n → 6 * Rr n A ≤ n →
    ∀ ia ib ic, GridBox ia ib ic → StripBox ia ib ic → InBox n A m ia ib ic →
      HasCycle A (2 * m + 1)

/-- Non-strip boxes on the mid range (non-boundary instances). -/
def MidRegimeBox : Prop :=
  ∀ n, NStar ≤ n → n < n0 → ∀ A m, Inst n A m → 3 * kA A ≤ n → 6 * Rr n A ≤ n →
    ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → InBox n A m ia ib ic →
      HasCycle A (2 * m + 1)

/-- **The reduction proved in `MidMain.lean`**: the statement up to `4800`, the three mid
regimes, and the asymptotic hypotheses of `asymTop_of_remaining'` give Erdős #883. -/
def MidReduction : Prop :=
  MainConjectureUpTo 4800 → MidRegimeSmallKappa → MidRegimeStrip → MidRegimeBox →
    AsymTop → MainConjecture

end Erdos883.Mid
