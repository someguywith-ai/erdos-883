import Erdos883.AsymCRT
import Erdos883.AsymRankin
import Erdos883.AsymBox
import Erdos883.CnBasic
import Erdos883.Bridge

/-!
# Specification of the asymptotic certificate (`n ≥ 81,578`) — L14

Definitions and propositions only: **no proofs and no axioms in this file.** Every analytic
ingredient of the asymptotic certificate (manuscript Sections 8–10, `agents/p1/N0_FINAL.md`,
`agents/u3/REPORT.md`, `agents/o3/PROOFS.md`) is stated as a `Prop`. Which of them are proved
(and where) is recorded in `Erdos883/AsymReduce.lean` and in L14's report.

Conventions. `q = n/6`; all model quantities are in units of `q`, `u = 6/n`. For an instance
`(n, A, m)` with `A ⊆ [1,n]`, `|A| = f(n)+1`, `2 ≤ m ≤ n/6`:
`k = #(A ∩ U)` (units), `r = #(T ∖ A)` (deleted odd multiples of 3); `κ = k/q`, `ρ_T = r/q`,
`μ = m/q`. Boxes are given by integer indices `(ia, ib, ic)`, i.e. `(a,b,c) = (ia,ib,ic)/20`.

Contents.
* §0  the statement at `n` and the top-level target `AsymTop`;
* §1  (i)   CRT-atom counting with the L1 constant (`CRTUnits`, `CRTT`);
* §2  (iii) Rankin tail bounds (`RankinZ`, `RankinHalf`, `RankinTail`);
* §3  (ii)  `n`-uniform quantile bounds for certified values and for `ρ₅` (`QuantileU`, …);
* §4  Lemma C (rank → model CDF);
* §5  (iv)  the Cell Lemma (`CellLemmaL` bulk shape, `CellLemmaEnds` explicit shapes);
* §6  (v)   plateau facts and the Uniform Lemma (folded into `BoxSound`);
* §7  (vi)  the box certificate (`Box.boxCertAt`, transcribed from `p1core.py` in
            `AsymBox.lean`) and its soundness `BoxSound`;
* §8  the regimes and the top-level reduction statement `AsymReduction`.
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn

/-! ## 0. The target -/

/-- The asymptotic threshold. -/
def n0 : ℕ := 81578

/-- The statement of Erdős #883 (Q1) at a single `n`. -/
def StatementAt (n : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1)

/-- **Top-level target of the asymptotic certificate.** -/
def AsymTop : Prop := ∀ n : ℕ, n0 ≤ n → StatementAt n

/-- Number of units in `A`. -/
def kA (A : Finset ℕ) : ℕ := (A.filter IsU).card

/-- An instance of the reduced problem: `|A| = f(n)+1` and `2 ≤ m ≤ n/6`. -/
def Inst (n : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
  A ⊆ Icc 1 n ∧ A.card = f n + 1 ∧ 2 ≤ m ∧ m ≤ n / 6

/-! ## 1. (i) CRT-atom counting -/

/-- (i) units: for every `n` and every threshold family `{S ⊆ P31 : ρ(S) ≤ t}` (these are the
513 up-closed families used), the count of units with signature in the family is within `533`
of `(n/3)·mass` (`533 = ⌈(2/3)·799⌉`, `799` = max L1 norm of the Möbius coefficients). -/
def CRTUnits : Prop :=
  ∀ (n : ℕ) (t : ℚ), |(cntF n Uc (thrFam t) : ℚ) - (n / 3 : ℚ) * mass (thrFam t)| ≤ 533

/-- (i) `T`-class (`x ≡ 3 mod 6`), with the manuscript's constant `799`. -/
def CRTT : Prop :=
  ∀ (n : ℕ) (t : ℚ), |(cntF n Tc (thrFam t) : ℚ) - (n / 6 : ℚ) * mass (thrFam t)| ≤ 799

/-! ## 2. (iii) Rankin tail bounds -/

/-- The exceptional set `Z1 ∪ Z2`: `ρ₅(x) < 1/2` or large-prime part `h(x) < 9/10`. -/
def Zexc (x : ℕ) : Prop := rho5 x < 1 / 2 ∨ hTail x < 9 / 10

instance : DecidablePred Zexc := fun x => by unfold Zexc; infer_instance

/-- (iii) combined form used by the atoms: `#(Z1 ∪ Z2) ≤ ε·n` in both populations, all `n`. -/
def RankinZ (ε : ℚ) : Prop :=
  ∀ n : ℕ, (#{x ∈ Icc 1 n | Uc x ∧ Zexc x} : ℚ) ≤ ε * n ∧
    (#{x ∈ Icc 1 n | Tc x ∧ Zexc x} : ℚ) ≤ ε * n

/-- (iii) `f(1/2)`-form: `#{ρ₅ < 1/2} ≤ c·n` (used for the tail reserve `τ ≥ 24 c`). -/
def RankinHalf (c : ℚ) : Prop :=
  ∀ n : ℕ, (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < 1 / 2} : ℚ) ≤ c * n ∧
    (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < 1 / 2} : ℚ) ≤ c * n

/-- (iii) tail form: `#{h < 9/10} ≤ c·n` (`ε_tail(31, 0.10)`). -/
def RankinTail (c : ℚ) : Prop :=
  ∀ n : ℕ, (#{x ∈ Icc 1 n | Uc x ∧ hTail x < 9 / 10} : ℚ) ≤ c * n ∧
    (#{x ∈ Icc 1 n | Tc x ∧ hTail x < 9 / 10} : ℚ) ≤ c * n

/-- The manuscript's constants (T2b/U4): `ε₂ = 1.4513e-6`, `ε_tail = 4.6323e-6`. -/
def RankinManuscript : Prop :=
  RankinHalf (14513 / 10 ^ 10) ∧ RankinTail (46323 / 10 ^ 10)

/-! ## 3. (ii) Certified values and `n`-uniform quantile bounds -/

/-- The certified value: `1/2` on `Z1 ∪ Z2`, else `max(1/2, (9/10) ρ31(sig x))`. -/
def certV (x : ℕ) : ℚ := if Zexc x then 1 / 2 else max (1 / 2) (9 / 10 * rhoS (sig x))

/-- Model CDF of certified values (in units of `q`), units: atom `6ε + 533·u` at `1/2`
plus mass `2·mass(thrFam(10y/9))`. -/
def FU (ε : ℚ) (n : ℕ) (y : ℚ) : ℚ :=
  if y < 1 / 2 then 0 else 6 * ε + 533 * (6 / (n : ℚ)) + 2 * mass (thrFam (10 / 9 * y))

/-- Same for `T` (atom `6ε + 799·u`, mass `1·mass`). -/
def FT (ε : ℚ) (n : ℕ) (y : ℚ) : ℚ :=
  if y < 1 / 2 then 0 else 6 * ε + 799 * (6 / (n : ℚ)) + mass (thrFam (10 / 9 * y))

/-- (ii) quantile bound for certified values (units): `#{cert ≤ y} ≤ q·F_U(y)`, all `n, y`. -/
def QuantileU (ε : ℚ) : Prop :=
  ∀ (n : ℕ) (y : ℚ), 0 < n → (#{x ∈ Icc 1 n | Uc x ∧ certV x ≤ y} : ℚ) ≤ (n / 6 : ℚ) * FU ε n y

/-- (ii) `T`-class. -/
def QuantileT (ε : ℚ) : Prop :=
  ∀ (n : ℕ) (y : ℚ), 0 < n → (#{x ∈ Icc 1 n | Tc x ∧ certV x ≤ y} : ℚ) ≤ (n / 6 : ℚ) * FT ε n y

/-- (ii) in the form asked for: `#{x ≤ n unit : ρ₅(x) < θ} ≤ F(θ)·n + E`, uniformly in `n`,
with `F(θ) = ε + mass(thrFam(10θ/9))/3` and `E = 533`. -/
def RhoQuantileU (ε : ℚ) : Prop :=
  ∀ (n : ℕ) (θ : ℚ),
    (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < θ} : ℚ) ≤ (ε + mass (thrFam (10 / 9 * θ)) / 3) * n + 533

/-- (ii) `T`-class: `F(θ) = ε + mass/6`, `E = 400`. -/
def RhoQuantileT (ε : ℚ) : Prop :=
  ∀ (n : ℕ) (θ : ℚ),
    (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < θ} : ℚ) ≤ (ε + mass (thrFam (10 / 9 * θ)) / 6) * n + 400

/-! ## 4. Lemma C (rank domination with a placeholder atom) -/

/-- Lemma C: if `#{x ∈ S : val x ≤ y} ≤ q·F(y)` for all `y`, then every `x ∈ S` satisfies
`rank(x) ≤ q·F(val x)`, where `rank(x) = #{x' ∈ S : val x' ≤ val x}`; equivalently the `i`-th
smallest value is `≥ Q(i/q)` for the left inverse `Q` of `F`. -/
def LemmaC : Prop :=
  ∀ (S : Finset ℕ) (val : ℕ → ℚ) (q : ℚ) (F : ℚ → ℚ),
    (∀ y, (#{x ∈ S | val x ≤ y} : ℚ) ≤ q * F y) →
      ∀ x ∈ S, (#{x' ∈ S | val x' ≤ val x} : ℚ) ≤ q * F (val x)

/-! ## 5. (iv) The Cell Lemma -/

/-- Number of maximal runs of `true` in a Boolean list. -/
def runsB : List Bool → Bool → ℕ
  | [], _ => 0
  | b :: r, prev => (if b && !prev then 1 else 0) + runsB r b

/-- `RUNS(v)` for one interleave: runs of `true` in each of the two parity chains. -/
def runs2 (ok : List Bool) : ℕ :=
  runsB (((List.range ok.length).filter (fun a => a % 2 = 0)).map (fun a => ok.getD a false)) false +
  runsB (((List.range ok.length).filter (fun a => a % 2 = 1)).map (fun a => ok.getD a false)) false

/-- Heavy-first interleave of a function on `[0,N)` as a list. -/
def ilList (N : ℕ) (z : ℕ → ℚ) : List ℚ := (List.range N).map (fun k => z (Erdos883.ilIdx N k))

/-- Consecutive products of a list, mapped through `Λ`. -/
def pairLB (Λ : ℚ → ℚ) (l : List ℚ) : List ℚ := List.zipWith (fun a b => Λ (a * b)) l l.tail

/-- Window hypotheses (U3): `(H0) M ≤ l q`; `(H1)` top-anchored domination
`z r ≥ g(l - (N-1-r)/q)`; `(H2) 2 ≤ N ≤ ⌊l q⌋ + 1`; `z` sorted, `g` monotone and `≥ 0`. -/
def WindowHyp (q l : ℚ) (M N : ℕ) (g : ℚ → ℚ) (z : ℕ → ℚ) : Prop :=
  0 < q ∧ 2 ≤ M ∧ Monotone g ∧ (∀ s, 0 ≤ g s) ∧
    (∀ i j, i ≤ j → j < N → z i ≤ z j) ∧
    (M : ℚ) ≤ l * q ∧
    (∀ r < N, g (l - ((N - 1 - r : ℕ) : ℚ) / q) ≤ z r) ∧
    2 ≤ N ∧ ((N : ℚ) - 1 ≤ l * q)

/-- **(iv) Cell Lemma, bulk shape (L).** Model cell values `c a = g(a·l/M)`. For every
threshold `v`, the number of real interleave pairs with `LB ≤ v` is strictly less than
`q·(l/M)·#{model pairs ≤ v} + q·(l/M) + RUNS(v) + E`. U3: `E = 2`; P1/S2 use `C0 = 6`.
(L14's random test of exactly this statement: 60,000 instances, 0 violations even with `E = 0`;
dropping the `q·(l/M)` term gives violations, `agents/l14/cell_test.py`.) -/
def CellLemmaL (E : ℕ) : Prop :=
  ∀ (q l : ℚ) (M N : ℕ) (g Λ : ℚ → ℚ) (z : ℕ → ℚ),
    WindowHyp q l M N g z → Monotone Λ →
    ∀ v : ℚ,
      let real := pairLB Λ (ilList N z)
      let model := pairLB Λ (ilList M (fun a => g (a * l / M)))
      ((real.filter (· ≤ v)).length : ℚ) <
        q * (l / M) * ((model.filter (· ≤ v)).length : ℚ) + q * (l / M) +
          (runs2 (model.map (fun x => decide (x ≤ v))) : ℚ) + E

/-- **(iv) Cell Lemma, explicit shapes (B) bridge and (F) full block, either orientation.**
Real list `[α] ++ IL(interior) ++ [β]` against the model list `[α'] ++ IL(model interior) ++
[β']` with `α ≥ α' ≥ 0`, `β ≥ β' ≥ 0`. (B): real interior `z_0..z_{N-2}`, `β = z_{N-1}`, model
interior cells `0..M-2`, `β' = c_{M-1}`, deficit `D = 2l/M`. (F): interior all `N` resp. `M`,
`D = l/M`. End pairs count one demand each; interior model pairs weigh `q·l/M`.
U3: `E = 1`. (L14 random test, `agents/l14/cell_test2.py`: 40,000 instances, 0 violations.) -/
def CellLemmaEnds (E : ℕ) : Prop :=
  ∀ (q l : ℚ) (M N : ℕ) (g Λ : ℚ → ℚ) (z : ℕ → ℚ) (bridge orient : Bool) (α α' β β' : ℚ),
    WindowHyp q l M N g z → Monotone Λ → 0 ≤ α' → α' ≤ α → 0 ≤ β' → β' ≤ β →
    ∀ v : ℚ,
      let c : ℕ → ℚ := fun a => g (a * l / M)
      let Ni := if bridge then N - 1 else N
      let Mi := if bridge then M - 1 else M
      let bR := if bridge then z (N - 1) else β
      let bM := if bridge then c (M - 1) else β'
      let oR := if orient then (ilList Ni z).reverse else ilList Ni z
      let oM := if orient then (ilList Mi c).reverse else ilList Mi c
      let real := pairLB Λ ([α] ++ oR ++ [bR])
      let model := pairLB Λ ([α'] ++ oM ++ [bM])
      let inner := (model.drop 1).dropLast
      let ends : ℕ := (if model.headD 0 ≤ v then 1 else 0) + (if model.getLastD 0 ≤ v then 1 else 0)
      let D : ℚ := (if bridge then 2 else 1) * (l / M)
      ((real.filter (· ≤ v)).length : ℚ) <
        q * (l / M) * ((inner.filter (· ≤ v)).length : ℚ) + ends + q * D +
          (runs2 (inner.map (fun x => decide (x ≤ v))) : ℚ) + E

/-! ## 6. (v) Plateau facts (inclusion–exclusion error and existence threshold) -/

/-- `ω₅(ab) ≤ w` for all `1 ≤ a, b ≤ n` (so the inclusion–exclusion error is `≤ 2^w`). -/
def OmegaPair (n w : ℕ) : Prop :=
  ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a ≤ n → b ≤ n → omega5 (a * b) ≤ w

/-- `ω₅(a) ≤ w` for all `1 ≤ a ≤ n`. -/
def OmegaOne (n w : ℕ) : Prop := ∀ a : ℕ, a ≠ 0 → a ≤ n → omega5 a ≤ w

/-- Plateau condition at `n` relative to a reference `(nref, e, thr)`:
`2^{ω₅(ab)} · 6/n ≤ e · 6/nref` and `(2^{max(5,ω₅(a))} + 2)·6/n ≤ thr · 6/nref`. -/
def PlateauOK (n nref : ℕ) (e thr : ℚ) : Prop :=
  (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a ≤ n → b ≤ n → (2 : ℚ) ^ omega5 (a * b) * nref ≤ e * n) ∧
  (∀ a : ℕ, a ≠ 0 → a ≤ n → ((2 : ℚ) ^ max 5 (omega5 a) + 2) * nref ≤ thr * n)

/-- P1's constants (`C0 = 6`, `RES = 16`, `τ = 3.5e-5`, `ε = 6.1e-6`). -/
def K1 : Box.Consts := {}

/-- Constants for the infinite plateau, where `Z1 ∪ Z2` can be non-empty: `ε = 10⁻⁴`,
`τ = 10⁻³` (L14 re-ran P1's full grid at `n_ref = 7,159,295` with these: all 12,161 boxes
pass, minimum gap 38,858.6 demands; `agents/l14/out_tail_eps1e-4.txt`). -/
def Ktail : Box.Consts := { eps := 1 / 10 ^ 4, tail := 1 / 10 ^ 3 }

/-- The five reference points `(constants, nref, e, THR coefficient)` covering `[81578, ∞)`:
P1's runs (`ε = 6.1e-6`) for the four finite plateaus, L14's run for the tail. -/
def plateaus : List (Box.Consts × ℕ × ℚ × ℚ) :=
  [(K1, 81578, 256, 34), (K1, 187891, 512, 34), (K1, 1113959, 1024, 34),
    (K1, 1616615, 1024, 66), (Ktail, 7159295, 2048, 66)]

/-- The analytic input at `n` used by the atoms: `#(Z1∪Z2) ≤ ε n` and `#{ρ₅ < 1/2} ≤ c n`
in both populations (the latter pays the tail demands, `τ ≥ 24 c`). -/
def ZBoundAt (n : ℕ) (ε c : ℚ) : Prop :=
  (#{x ∈ Icc 1 n | Uc x ∧ Zexc x} : ℚ) ≤ ε * n ∧ (#{x ∈ Icc 1 n | Tc x ∧ Zexc x} : ℚ) ≤ ε * n ∧
  (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < 1 / 2} : ℚ) ≤ c * n ∧
  (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < 1 / 2} : ℚ) ≤ c * n

/-- **(v) Plateau cover**: every `n ≥ 81578` has a reference point `nref ≤ n` in `plateaus`
for which the plateau condition holds and the atoms of its constants are valid at `n`.
(Finite plateaus: `W2`/`W` breakpoints; tail `n ≥ 7,159,295`: `sup e(n)·N_T/n = 2048`;
atoms: `Z1 ∪ Z2 = ∅` below `P7`, Rankin above.) -/
def PlateauCover : Prop :=
  ∀ n : ℕ, n0 ≤ n → ∃ p ∈ plateaus, p.2.1 ≤ n ∧ PlateauOK n p.2.1 p.2.2.1 p.2.2.2 ∧
    ZBoundAt n p.1.eps (p.1.tail / 24)

/-! ## 7. (vi) The box certificate and its soundness -/

/-- Box indices `(ia, ib, ic)` of P1's grid: `1 ≤ ia ≤ 39`, `ib ≤ min(ia, 19)`, `ic ≤ 19`. -/
def GridBox (ia ib ic : ℕ) : Prop := 1 ≤ ia ∧ ia ≤ 39 ∧ ib ≤ ia ∧ ib ≤ 19 ∧ ic ≤ 19

/-- The 19 strip boxes `b = a`, `c = 19/20` (O3's strip theorem). -/
def StripBox (ia ib ic : ℕ) : Prop := ib = ia ∧ ic = 19

/-- The instance `(n,A,m)` lies in box `(ia,ib,ic)`:
`ia/20 ≤ κ ≤ (ia+1)/20`, `ib/20 ≤ ρ_T ≤ (ib+1)/20`, `ic/20 < μ ≤ (ic+1)/20`
(integer form: `κ/20 = 120k/n` etc.). -/
def InBox (n : ℕ) (A : Finset ℕ) (m ia ib ic : ℕ) : Prop :=
  ia * n ≤ 120 * kA A ∧ 120 * kA A ≤ (ia + 1) * n ∧
  ib * n ≤ 120 * Rr n A ∧ 120 * Rr n A ≤ (ib + 1) * n ∧
  ic * n < 120 * m ∧ 120 * m ≤ (ic + 1) * n

/-- The five reference runs (P1 `full_*_M400.txt`, Q2 rerun; tail: L14 with `Ktail`): explicit-model box certificate at
each plateau start, `M = 400` with per-box fallback `200, 100, 50`.
**This is a pure computation**, kernel-checked in `AsymBoxCertAll.boxCertificates_holds`. -/
def BoxCertificates : Prop :=
  ∀ p ∈ plateaus, Box.boxCertAt p.1 p.2.1 p.2.2.1 p.2.2.2 [400, 200, 100, 50]

/-- **(vi) Soundness of the box certificate**, with the Uniform Lemma folded in: a passing
certificate at a reference point `(nref, e, thr)` with constants `K` implies, at every `n` where
the atoms are valid (`ZBoundAt n K.eps (K.tail/24)`), `Supplies A m` for every instance at
every `n ≥ nref` satisfying the plateau condition, whose parameters lie in a non-strip box.
Quantified only over the five reference plateaus (constants `K1`/`Ktail`), so that the free
fields `cU, cT, C0, RES` of `Box.Consts` cannot be chosen to make the slack trivial (V3 finding).
Internally this is: Domination (R1) + rank shift / Lemma X (R2) + Lemma C + CRT atoms (i) +
Rankin (iii) + Cell Lemma (iv) + Uniform Lemma (v) + Shift Lemma + defect-partner existence
(R2 B2) + box-cover monotonicities M1–M5 (S2) + Lemma G. -/
def BoxSound : Prop :=
  ∀ p ∈ plateaus, Box.boxCertAt p.1 p.2.1 p.2.2.1 p.2.2.2 [400, 200, 100, 50] →
    ∀ n : ℕ, p.2.1 ≤ n → PlateauOK n p.2.1 p.2.2.1 p.2.2.2 → ZBoundAt n p.1.eps (p.1.tail / 24) →
      ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic →
        InBox n A m ia ib ic → Supplies A m

/-! ## 8. Regimes and the top-level reduction -/

/-- Small `κ` (S1): `k < q/20`. -/
def RegimeSmallKappa : Prop :=
  ∀ n, n0 ≤ n → ∀ A m, Inst n A m → 120 * kA A < n → HasCycle A (2 * m + 1)

/-- Strip (O3 Part A): instances in one of the 19 strip boxes. -/
def RegimeStrip : Prop :=
  ∀ n, n0 ≤ n → ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic → StripBox ia ib ic →
    InBox n A m ia ib ic → HasCycle A (2 * m + 1)

/-- Box regime: instances in a non-strip box (`κ ∈ [1/20, 2]`, `ρ_T ∈ [0,1]`). -/
def RegimeBox : Prop :=
  ∀ n, n0 ≤ n → ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic →
    InBox n A m ia ib ic → HasCycle A (2 * m + 1)

/-- Boundary points outside every box: `κ > 2` (all units present, `N > 2q`) or `ρ_T > 1`
(all of `T` deleted, `|T| > q`). U1 F3 / O6: "harmless by a direct argument" (unaudited). -/
def RegimeBoundary : Prop :=
  ∀ n, n0 ≤ n → ∀ A m, Inst n A m → (n < 3 * kA A ∨ n < 6 * Rr n A) → HasCycle A (2 * m + 1)

/-- Theorem Z2 (O3 Part B, `n ≥ P7 = 37,182,145`) is not a separate regime: it is the
justification, inside each of the regimes above, for vertices with `ρ < 1/2` (where
`certV > ρ₅`). In this specification it is part of `BoxSound`, `RegimeStrip`,
`RegimeSmallKappa`. -/
def P7 : ℕ := 37182145

/-- **The reduction to be proved**: the four regimes imply the top-level statement. -/
def AsymReduction : Prop :=
  RegimeSmallKappa → RegimeStrip → RegimeBox → RegimeBoundary → AsymTop

/-- **The box-regime reduction**: certificate + soundness + plateau cover give `RegimeBox`. -/
def BoxReduction : Prop := BoxCertificates → BoxSound → PlateauCover → RegimeBox

end Erdos883.Asym
