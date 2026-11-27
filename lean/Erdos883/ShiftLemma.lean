import Erdos883.Lists
import Erdos883.LemmaG
import Mathlib.Data.Fintype.Sum

/-!
# Shift Lemma: the forms used by the mid-range and asymptotic arguments  (F2)

The corrected Combination/Shift Lemma (manuscript `lem:shift`, inserted values `≥ s + τ`) is
`Erdos883.shift_lemma` in `Lists.lean`. This file adds the specialisations used downstream:

* `DGood.mono` : `Δ`-good ⇒ `Δ'`-good for `Δ' ≤ Δ`;
* `shift_insert` : `τ = 0` (M1 strip / small-κ: `Δ ≥ s`, `I ≥ s`), with `s = |Ins|`;
* `shift_insert_le` : the same with only an upper bound `|Ins| ≤ S` (e.g. `S = 2` for the
  `t ≤ 2` blocks of M1's strip certificate, or `S = r + 2` for the small-κ certificate);
* `shift_insert_sub` : first lower every base entry by `σ ≤ Δ` (the inclusion–exclusion error
  `e`, Lemma `lem:mono`(c)), then insert;
* `lemmaG_shift` : the conclusion fed to Lemma G — an injective choice of candidates for the
  demands of base list `⊎` inserted list.
-/

namespace Erdos883

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Weakening the margin. -/
theorem DGood.mono {Δ Δ' : α} {Λ : Multiset α} (h : DGood Δ Λ) (hΔ : Δ' ≤ Δ) : DGood Δ' Λ :=
  fun i => (card_filter_lt_mono Λ (by linarith)).trans (h i)

/-- **Shift Lemma, `τ = 0`.** A `Δ`-good base list plus `s = |Ins|` inserted entries, each
`≥ I`, is good when `s ≤ Δ` and (`s = 0` or `s ≤ I`). -/
theorem shift_insert {Δ I : α} {Λ Ins : Multiset α} (hΛ : DGood Δ Λ)
    (hIns : ∀ x ∈ Ins, I ≤ x) (hΔ : (Ins.card : α) ≤ Δ) (hI : Ins.card = 0 ∨ (Ins.card : α) ≤ I) :
    GoodL (Λ + Ins) := by
  have h := shift_lemma (τ := 0) (Θ := 0) hΛ hIns (by intro i; simp) (by simp)
    (by simpa using hΔ) (by simpa using hI)
  simpa using h

/-- **Shift Lemma with a bound on the number of inserted demands** (M1: `s ≤ 2` for blocks with
`t ≤ 2`; `s ≤ r + 2` in the small-κ regime): `|Ins| ≤ S`, `S ≤ Δ`, `S ≤ I`. -/
theorem shift_insert_le {Δ I : α} {S : ℕ} {Λ Ins : Multiset α} (hΛ : DGood Δ Λ)
    (hIns : ∀ x ∈ Ins, I ≤ x) (hS : Ins.card ≤ S) (hΔ : (S : α) ≤ Δ) (hI : (S : α) ≤ I) :
    GoodL (Λ + Ins) := by
  have hS' : (Ins.card : α) ≤ S := by exact_mod_cast hS
  exact shift_insert hΛ hIns (le_trans hS' hΔ) (Or.inr (le_trans hS' hI))

/-- Lower the base list by `σ ≤ Δ` (clipping at `0`), then insert (`|Ins| ≤ Δ - σ`, entries
`≥ I ≥ |Ins|`). -/
theorem shift_insert_sub {Δ σ I : α} {Λ Ins : Multiset α} (hΛ : DGood Δ Λ) (hσ : σ ≤ Δ)
    (hIns : ∀ x ∈ Ins, I ≤ x) (hΔ : (Ins.card : α) ≤ Δ - σ)
    (hI : Ins.card = 0 ∨ (Ins.card : α) ≤ I) :
    GoodL ((Λ.map fun l => max 0 (l - σ)) + Ins) :=
  shift_insert (hΛ.map_sub hσ) hIns hΔ hI

/-- **Lemma G after the Shift Lemma.** Demands indexed by `ι ⊕ κ` (base demands `ι`, inserted
demands `κ`) with candidate sets `X`; base lower bounds `lam` forming a `Δ`-good list, inserted
lower bounds `mu ≥ I`, `|κ| ≤ Δ`, `|κ| ≤ I`, and every lower bound at most the true number of
candidates. Then the candidates can be chosen injectively. -/
theorem lemmaG_shift {ι κ β : Type*} [Fintype ι] [Fintype κ] [DecidableEq β]
    (X : ι ⊕ κ → Finset β) (lam : ι → α) (mu : κ → α) {Δ I : α}
    (hlam : ∀ d, lam d ≤ ((X (Sum.inl d)).card : α)) (hmu : ∀ d, mu d ≤ ((X (Sum.inr d)).card : α))
    (hgood : DGood Δ (Finset.univ.val.map lam)) (hI : ∀ d, I ≤ mu d)
    (hΔ : (Fintype.card κ : α) ≤ Δ) (hIκ : (Fintype.card κ : α) ≤ I) :
    ∃ x : ι ⊕ κ → β, Function.Injective x ∧ ∀ d, x d ∈ X d := by
  classical
  let L : ι ⊕ κ → α := Sum.elim lam mu
  refine lemmaG X L (fun d => by cases d <;> simp [L, hlam, hmu]) ?_
  have hsplit : (Finset.univ : Finset (ι ⊕ κ)).val.map L =
      Finset.univ.val.map lam + Finset.univ.val.map mu := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]
    rfl
  rw [hsplit]
  refine shift_insert hgood ?_ (by simpa using hΔ) (Or.inr (by simpa using hIκ))
  intro x hx
  obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hx
  exact hI d

end Erdos883
