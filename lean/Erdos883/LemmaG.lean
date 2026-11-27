import Erdos883.Lists
import Mathlib.Combinatorics.Hall.Finite

/-!
# Lemma G (sorted Hall)

`X_d` finite candidate sets, `λ_d ≤ |X_d|` with `{λ_d}` good (sorted `λ_(i) ≥ i`) ⟹ the `X_d`
have a system of distinct representatives.  Different demands may use different, overlapping
pools: only the sizes matter.  Proved from Mathlib's finite Hall theorem.
-/

namespace Erdos883

open Finset

/-- Lemma G (manuscript `lem:G`), general ordered-ring lower bounds `λ_d` (e.g. `ℤ`, `ℚ`, `ℝ`). -/
theorem lemmaG {α ι β : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    [Fintype ι] [DecidableEq β] (X : ι → Finset β) (lam : ι → α)
    (hlam : ∀ d, lam d ≤ ((X d).card : α)) (hgood : GoodL (Finset.univ.val.map lam)) :
    ∃ x : ι → β, Function.Injective x ∧ ∀ d, x d ∈ X d := by
  classical
  refine (Finset.all_card_le_biUnion_card_iff_existsInjective' X).mp ?_
  intro S
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · omega
  obtain ⟨i, hi⟩ : ∃ i, S.card = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hg := hgood i
  rw [Multiset.filter_map, Multiset.card_map] at hg
  change (Finset.univ.filter _).card ≤ i at hg
  by_contra hcon
  have hall : ∀ d ∈ S, lam d < (i : α) + 1 + 0 := by
    intro d hd
    by_contra hge
    have h1 : ((i + 1 : ℕ) : α) ≤ ((X d).card : α) := by
      push_cast; exact le_trans (by simpa using not_lt.mp hge) (hlam d)
    have h2 : i + 1 ≤ (X d).card := by exact_mod_cast h1
    have h3 : (X d).card ≤ (S.biUnion X).card := card_le_card (subset_biUnion_of_mem X hd)
    omega
  have : S ⊆ Finset.univ.filter (fun d => lam d < (i : α) + 1 + 0) := by
    intro d hd; simpa using hall d hd
  have := card_le_card this
  simp only [Function.comp] at hg
  omega

/-- Lemma G, counting form with the true set sizes: if for every `i` at most `i` of the sets have
fewer than `i + 1` elements, an injective choice `x_d ∈ X_d` exists. -/
theorem lemmaG_card {ι β : Type*} [Fintype ι] [DecidableEq β] (X : ι → Finset β)
    (h : ∀ i : ℕ, (Finset.univ.filter fun d => (X d).card < i + 1).card ≤ i) :
    ∃ x : ι → β, Function.Injective x ∧ ∀ d, x d ∈ X d := by
  classical
  refine lemmaG (α := ℤ) X (fun d => ((X d).card : ℤ)) (fun d => le_rfl) ?_
  intro i
  rw [Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter _).card ≤ i
  refine le_trans (le_of_eq ?_) (h i)
  congr 1
  apply Finset.filter_congr
  intro d _
  simp only [Function.comp]
  omega

/-- Lemma G, sorted form over `Fin m`: if some ordering `σ` has `|X_{σ i}| ≥ i + 1`
(0-based `i`), there is an injective choice `x_i ∈ X_i`. -/
theorem lemmaG_sorted {m : ℕ} {β : Type*} [DecidableEq β] (X : Fin m → Finset β)
    (σ : Equiv.Perm (Fin m)) (h : ∀ i : Fin m, (i : ℕ) + 1 ≤ (X (σ i)).card) :
    ∃ x : Fin m → β, Function.Injective x ∧ ∀ d, x d ∈ X d := by
  classical
  refine lemmaG_card X fun i => ?_
  have hsub : (Finset.univ.filter fun d => (X d).card < i + 1).image σ.symm ⊆
      (Finset.univ.filter fun j : Fin m => (j : ℕ) < i) := by
    intro j hj
    simp only [mem_image, mem_filter, mem_univ, true_and] at hj ⊢
    obtain ⟨d, hd, rfl⟩ := hj
    have := h (σ.symm d)
    simp only [Equiv.apply_symm_apply] at this
    omega
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ σ.symm.injective] at h1
  refine h1.trans ?_
  calc (Finset.univ.filter fun j : Fin m => (j : ℕ) < i).card
      ≤ (Finset.range i).card := by
        apply card_le_card_of_injOn (f := fun j : Fin m => (j : ℕ))
        · intro j hj; simpa using hj
        · intro a _ b _ hab; exact Fin.ext hab
    _ = i := card_range i

end Erdos883
