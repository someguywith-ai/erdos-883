import Erdos883.AssemblyShapes

/-!
# The `C(n)` implication: interface between cycle assembly and the computation

agents/p2/REPORT.md §2 proves "C(n) ⟹ the statement at n" in nine steps. Steps 1–8 (reduction,
strategy choice, rank domination, forced vertices, pool bounds, position-wise domination,
m-ranges, family C) only produce **lower bounds** `λ_d ≤ |X_d|` on the candidate sets of the `m`
demands together with the fact that the list `λ` is *good*. Step 9 (Lemma G + cycle assembly)
turns that into `C_{2m+1}`. This file formalizes step 9 completely, with Lemma G taken as a
hypothesis (`LemmaGStatement`, proved by agent L1 in `Erdos883/LemmaG.lean`; an adapter is all
that is needed).

* `TUStrategy A m`, `UUStrategy A m` : the shape data (bridges, block, defect edge), all
  proof-relevant, with their demand families.
* `Supplies A m` : some strategy exists whose demand family admits a good list of lower bounds.
  **This is exactly what the computational part must supply** (pool-count lemmas, rank
  domination, and the 140,316 C(n) runs).
* `hasCycle_of_supplies` : `LemmaGStatement → Supplies A m → HasCycle A (2m+1)`.
* `mainConjecture_of_supplies` : if `Supplies A m` holds in the range of the conjecture, then
  `MainConjecture` holds (given Lemma G).
-/

namespace Erdos883

namespace Assembly

open Finset

/-- A list `λ 0, …, λ (m-1)` is *good*: `#{d < m | λ d ≤ v} ≤ v` for every `v`
(equivalently the sorted list satisfies `λ_(i) ≥ i`). -/
def GoodList (m : ℕ) (lam : ℕ → ℕ) : Prop :=
  ∀ v : ℕ, ((range m).filter fun d => lam d ≤ v).card ≤ v

/-- **Lemma G (sorted Hall)**, as a proposition: lower bounds forming a good list force an SDR.
Proved in `Erdos883/LemmaG.lean` (agent L1); here it is only a hypothesis. -/
def LemmaGStatement : Prop :=
  ∀ (m : ℕ) (X : ℕ → Finset ℕ) (lam : ℕ → ℕ),
    (∀ d < m, lam d ≤ (X d).card) → GoodList m lam → ∃ s, IsSDR m X s

/-- Data of a TU strategy for `C_{2m+1}` in `G(A)`. -/
structure TUStrategy (A : Finset ℕ) (m : ℕ) where
  t : ℕ
  j : ℕ
  τ : ℕ → ℕ
  w : ℕ → ℕ
  ht : 1 ≤ t
  hj : 1 ≤ j
  hm : t + j = m + 1
  hτA : ∀ i < t, τ i ∈ A
  hτT : ∀ i < t, IsT (τ i)
  hτ : ∀ i < t, ∀ i' < t, τ i = τ i' → i = i'
  hwA : ∀ i < j, w i ∈ A
  hwU : ∀ i < j, IsU (w i)
  hw : ∀ i < j, ∀ i' < j, w i = w i' → i = i'
  hdef : Nat.Coprime (w (j - 1)) (τ 0)

/-- Data of a UU (or, for `t = 0`, UU0) strategy for `C_{2m+1}` in `G(A)`. -/
structure UUStrategy (A : Finset ℕ) (m : ℕ) where
  t : ℕ
  j : ℕ
  u' : ℕ
  τ : ℕ → ℕ
  w : ℕ → ℕ
  hj : 2 ≤ j
  hm : t + j = m + 1
  hτA : ∀ i < t, τ i ∈ A
  hτT : ∀ i < t, IsT (τ i)
  hτ : ∀ i < t, ∀ i' < t, τ i = τ i' → i = i'
  hu'A : u' ∈ A
  hu'U : IsU u'
  hwA : ∀ i < j - 1, w i ∈ A
  hwU : ∀ i < j - 1, IsU (w i)
  hw : ∀ i < j - 1, ∀ i' < j - 1, w i = w i' → i = i'
  hu'w : ∀ i < j - 1, w i ≠ u'
  hdef : Nat.Coprime (w (j - 2)) u'

def TUStrategy.demands {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) : ℕ → Finset ℕ :=
  demandTU A S.t S.τ S.w

def UUStrategy.demands {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) : ℕ → Finset ℕ :=
  demandUU A S.t S.u' S.τ S.w

/-- Cycle assembly from a TU strategy and an SDR (given as data). -/
theorem TUStrategy.hasCycle {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) {s : ℕ → ℕ}
    (hs : IsSDR m S.demands s) : HasCycle A (2 * m + 1) :=
  assembly_TU A m S.t S.j S.τ S.w s S.ht S.hj S.hm S.hτA S.hτT S.hτ S.hwA S.hwU S.hw S.hdef hs

/-- Cycle assembly from a UU/UU0 strategy and an SDR (given as data). -/
theorem UUStrategy.hasCycle {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) {s : ℕ → ℕ}
    (hs : IsSDR m S.demands s) : HasCycle A (2 * m + 1) :=
  assembly_UU A m S.t S.j S.u' S.τ S.w s S.hj S.hm S.hτA S.hτT S.hτ S.hu'A S.hu'U S.hwA S.hwU
    S.hw S.hu'w S.hdef hs

/-- The demand family `X` has lower bounds forming a good list. -/
def HasGoodBounds (m : ℕ) (X : ℕ → Finset ℕ) : Prop :=
  ∃ lam : ℕ → ℕ, (∀ d < m, lam d ≤ (X d).card) ∧ GoodList m lam

/-- **What the computational part of `C(n)` must supply** for a given `A` and `m`: a TU or
UU/UU0 strategy whose demand family has good lower bounds. -/
def Supplies (A : Finset ℕ) (m : ℕ) : Prop :=
  (∃ S : TUStrategy A m, HasGoodBounds m S.demands) ∨
    (∃ S : UUStrategy A m, HasGoodBounds m S.demands)

/-- Variant with the SDR as data (no Lemma G needed). -/
def SuppliesSDR (A : Finset ℕ) (m : ℕ) : Prop :=
  (∃ S : TUStrategy A m, ∃ s, IsSDR m S.demands s) ∨
    (∃ S : UUStrategy A m, ∃ s, IsSDR m S.demands s)

theorem hasCycle_of_suppliesSDR {A : Finset ℕ} {m : ℕ} (h : SuppliesSDR A m) :
    HasCycle A (2 * m + 1) := by
  rcases h with ⟨S, s, hs⟩ | ⟨S, s, hs⟩
  · exact S.hasCycle hs
  · exact S.hasCycle hs

theorem suppliesSDR_of_supplies (hG : LemmaGStatement) {A : Finset ℕ} {m : ℕ}
    (h : Supplies A m) : SuppliesSDR A m := by
  rcases h with ⟨S, lam, hlam, hgood⟩ | ⟨S, lam, hlam, hgood⟩
  · exact Or.inl ⟨S, hG m _ lam hlam hgood⟩
  · exact Or.inr ⟨S, hG m _ lam hlam hgood⟩

/-- **Step 9 of the C(n) theorem**: Lemma G + cycle assembly. -/
theorem hasCycle_of_supplies (hG : LemmaGStatement) {A : Finset ℕ} {m : ℕ}
    (h : Supplies A m) : HasCycle A (2 * m + 1) :=
  hasCycle_of_suppliesSDR (suppliesSDR_of_supplies hG h)

/-- **C(n) skeleton at a single `n`.** If the computation supplies a strategy with good bounds
for every `A ⊆ [1,n]` with `|A| > f n` and every `1 ≤ m ≤ n/6`, then the conjecture holds at
`n`. -/
theorem statement_at_of_supplies (hG : LemmaGStatement) (n : ℕ)
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
      ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → Supplies A m) :
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
      ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) :=
  fun A hA hc m hm hmn => hasCycle_of_supplies hG (h A hA hc m hm hmn)

/-- **C(n) skeleton, global form.** -/
theorem mainConjecture_of_supplies (hG : LemmaGStatement)
    (h : ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
      ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → Supplies A m) : MainConjecture :=
  fun n => statement_at_of_supplies hG n (h n)

end Assembly

end Erdos883
