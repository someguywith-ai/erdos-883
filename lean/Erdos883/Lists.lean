import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith

set_option linter.unusedSectionVars false

/-!
# List toolbox (manuscript Section "Lemma G and list operations")

Lower-bound lists are multisets over an ordered commutative ring `α` (`ℤ`, `ℚ`, `ℝ`, …).
* `DGood Δ Λ` (`Δ`-good: sorted `λ_(j) ≥ j + Δ`), `GoodL = DGood 0`; `dgood_iff_sorted`, `dgood_iff_lt`.
* Monotone operations (Lemma `lem:mono`): `DGood.of_le`, `DGood.of_inj`, `DGood.of_forall₂`,
  `DGood.of_le_forall₂`, `DGood.map_sub`.
* `shift_lemma`: corrected Combination/Shift Lemma (inserted values `≥ s + τ`).
* Heavy/light interleave `ilF`/`IL`: `ilF_last`, `IL_getLast`, `ilF_dom_prefix`,
  `il_pair_domination` (Lemma `lem:interleave`(a),(b)), `il_last_element` (Lemma `lem:last`).
-/


namespace Erdos883

section GoodL

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- `Δ`-good: the sorted list satisfies `λ_(j) ≥ j + Δ` (1-based), i.e.
for every `i`, at most `i` entries lie strictly below `i + 1 + Δ`. -/
def DGood (Δ : α) (Λ : Multiset α) : Prop :=
  ∀ i : ℕ, (Λ.filter (· < (i : α) + 1 + Δ)).card ≤ i

/-- good = `0`-good: `λ_(j) ≥ j`. (Named `GoodL`, "good list", to avoid clashing with the
tree-certificate predicate `Erdos883.Good` of `TreeCert.lean`.) -/
def GoodL (Λ : Multiset α) : Prop := DGood 0 Λ

lemma card_filter_lt_mono (Λ : Multiset α) {v w : α} (h : v ≤ w) :
    (Λ.filter (· < v)).card ≤ (Λ.filter (· < w)).card :=
  Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ hx => lt_of_lt_of_le hx h)

/-- Threshold form: a nonzero count below `v` is `< v - Δ`. -/
theorem dgood_iff_lt {Δ : α} {Λ : Multiset α} :
    DGood Δ Λ ↔ ∀ v : α, (Λ.filter (· < v)).card = 0 ∨
      ((Λ.filter (· < v)).card : α) + Δ < v := by
  constructor
  · intro h v
    rcases Nat.eq_zero_or_pos (Λ.filter (· < v)).card with h0 | hpos
    · exact Or.inl h0
    · right
      by_contra hle
      have hle : v ≤ ((Λ.filter (· < v)).card : α) + Δ := not_lt.mp hle
      obtain ⟨i, hi⟩ : ∃ i, (Λ.filter (· < v)).card = i + 1 := ⟨_ - 1, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hi] at hle
      have h1 := h i
      have h2 := card_filter_lt_mono Λ (v := v) (w := (i : α) + 1 + Δ) (by push_cast at hle; linarith)
      omega
  · intro h i
    rcases h ((i : α) + 1 + Δ) with h0 | hlt
    · omega
    · have : ((Λ.filter (· < (i : α) + 1 + Δ)).card : α) < (i : α) + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)

/-- Lemma 3.5(a): a sub-multiset of a `Δ`-good multiset is `Δ`-good. -/
theorem DGood.of_le {Δ : α} {Λ Λ' : Multiset α} (h : DGood Δ Λ) (hle : Λ' ≤ Λ) :
    DGood Δ Λ' := fun i =>
  (Multiset.card_le_card (Multiset.filter_le_filter _ hle)).trans (h i)

/-- Lemma 3.5(b), family form: if `φ` is injective and `f (φ d) ≤ f' d`, then goodness
of the values of `f` passes to the values of `f'`. -/
theorem DGood.of_inj {ι ι' : Type*} [Fintype ι] [Fintype ι'] {Δ : α} {f : ι → α}
    {f' : ι' → α} (h : DGood Δ (Finset.univ.val.map f)) (φ : ι' → ι)
    (hφ : Function.Injective φ) (hle : ∀ d, f (φ d) ≤ f' d) :
    DGood Δ (Finset.univ.val.map f') := by
  classical
  intro i
  have h1 := h i
  rw [Multiset.filter_map, Multiset.card_map] at h1 ⊢
  change (Finset.univ.filter _).card ≤ i at h1
  change (Finset.univ.filter _).card ≤ i
  refine le_trans ?_ h1
  rw [← Finset.card_image_of_injective _ hφ]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp] at hx ⊢
  obtain ⟨d, hd, rfl⟩ := hx
  exact lt_of_le_of_lt (hle d) hd

/-- Pointwise domination of lists (in any order): if `x_k ≤ y_k` and `x` is `Δ`-good, so is `y`. -/
theorem DGood.of_forall₂ {Δ : α} {x y : List α} (h : DGood Δ (x : Multiset α))
    (hxy : List.Forall₂ (· ≤ ·) x y) : DGood Δ (y : Multiset α) := by
  intro i
  refine le_trans ?_ (h i)
  simp only [Multiset.filter_coe, Multiset.coe_card]
  clear h
  induction hxy with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    by_cases hb : b < (i : α) + 1 + Δ
    · have ha : a < (i : α) + 1 + Δ := lt_of_le_of_lt hab hb
      simp [hb, ha, ih]
    · by_cases ha : a < (i : α) + 1 + Δ
      · simp [hb, ha]; omega
      · simp [hb, ha, ih]

/-- Lemma 3.5(b)-type combination: delete entries (sub-multiset `z ≤ x`), then raise
the remaining entries pointwise. -/
theorem DGood.of_le_forall₂ {Δ : α} {x z y : List α} (h : DGood Δ (x : Multiset α))
    (hzx : (z : Multiset α) ≤ x) (hzy : List.Forall₂ (· ≤ ·) z y) :
    DGood Δ (y : Multiset α) :=
  (h.of_le hzx).of_forall₂ hzy

/-- Sorted-list characterization: a sorted list is `Δ`-good iff `l[i] ≥ i + 1 + Δ`
for every (0-based) index `i`. -/
theorem dgood_iff_sorted {Δ : α} {l : List α} (hs : l.Pairwise (· ≤ ·)) :
    DGood Δ (l : Multiset α) ↔ ∀ (i : ℕ) (hi : i < l.length), (i : α) + 1 + Δ ≤ l[i] := by
  constructor
  · intro h i hi
    by_contra hlt
    have hlt : l[i] < (i : α) + 1 + Δ := not_le.mp hlt
    have hsub : ((l.take (i + 1)).filter (· < (i : α) + 1 + Δ)).Sublist
        (l.filter (· < (i : α) + 1 + Δ)) := (List.take_sublist _ _).filter _
    have hall : (l.take (i + 1)).filter (· < (i : α) + 1 + Δ) = l.take (i + 1) := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hj' : j < i + 1 := by simp at hj; omega
      simp only [List.getElem_take, decide_eq_true_eq]
      rcases Nat.lt_or_ge j i with hji | hji
      · exact lt_of_le_of_lt (List.pairwise_iff_getElem.mp hs j i (by omega) hi hji) hlt
      · have : j = i := by omega
        subst this; exact hlt
    have h1 := h i
    simp only [Multiset.filter_coe, Multiset.coe_card] at h1
    have h2 := hsub.length_le
    rw [hall, List.length_take] at h2
    omega
  · intro h i
    simp only [Multiset.filter_coe, Multiset.coe_card]
    rw [← List.take_append_drop i l, List.filter_append, List.length_append]
    have hd : (l.drop i).filter (· < (i : α) + 1 + Δ) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
      simp only [List.length_drop] at hj
      have hil : i < l.length := by omega
      refine le_trans (h i hil) ?_
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0; simp
      · exact List.pairwise_iff_getElem.mp hs i (i + j) hil (by omega) (by omega)
    rw [hd, List.length_nil, add_zero]
    exact (List.filter_sublist.length_le).trans (List.length_take_le _ _)

/-- Lemma 3.5(c): lowering every entry by `σ ≤ Δ` (and clipping at `0`) costs `σ` once. -/
theorem DGood.map_sub {Δ σ : α} {Λ : Multiset α} (h : DGood Δ Λ) (hσ : σ ≤ Δ) :
    DGood (Δ - σ) (Λ.map fun l => max 0 (l - σ)) := by
  intro i
  rw [Multiset.filter_map, Multiset.card_map]
  refine le_trans (le_of_eq ?_) (h i)
  congr 1
  apply Multiset.filter_congr
  intro x _
  have hpos : (0 : α) < (i : α) + 1 + (Δ - σ) := by
    have : (0 : α) ≤ i := Nat.cast_nonneg i
    linarith
  simp only [Function.comp, max_lt_iff, hpos, true_and]
  constructor <;> intro hx <;> linarith

/-- Combination / Shift Lemma (manuscript Lemma `lem:shift`, corrected form): `Λ` is `Δ`-good,
`Ins` has `s` entries each `≥ I`, `Θ` is good with `|Θ| ≤ τ`; if `Δ ≥ s + τ` and
(`s = 0` or `I ≥ s + τ`) then `Λ + Ins + Θ` is good. -/
theorem shift_lemma {Δ I : α} {τ : ℕ} {Λ Ins Θ : Multiset α} (hΛ : DGood Δ Λ)
    (hIns : ∀ x ∈ Ins, I ≤ x) (hΘ : GoodL Θ) (hΘc : Θ.card ≤ τ)
    (hΔ : (Ins.card : α) + τ ≤ Δ) (hI : Ins.card = 0 ∨ (Ins.card : α) + τ ≤ I) :
    GoodL (Λ + Ins + Θ) := by
  intro i
  simp only [Multiset.filter_add, Multiset.card_add]
  set v : α := (i : α) + 1 + 0
  set c := (Λ.filter (· < v)).card with hc
  set a := (Ins.filter (· < v)).card with ha
  set b := (Θ.filter (· < v)).card with hb
  have hb1 : b ≤ i := hΘ i
  have hb2 : b ≤ τ := (Multiset.card_le_card (Multiset.filter_le _ _)).trans hΘc
  have ha1 : a ≤ Ins.card := Multiset.card_le_card (Multiset.filter_le _ _)
  rcases dgood_iff_lt.mp hΛ v with hc0 | hclt
  · have hc0' : c = 0 := hc0
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · omega
    · obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hapos
      rw [Multiset.mem_filter] at hx
      have hIv : I < v := lt_of_le_of_lt (hIns x hx.1) hx.2
      rcases hI with hI0 | hI
      · omega
      · have : ((Ins.card + τ : ℕ) : α) < (i : α) + 1 := by push_cast; simp [v] at hIv; linarith
        have : Ins.card + τ < i + 1 := by exact_mod_cast this
        omega
  · rw [← hc] at hclt
    have : ((c + Ins.card + τ : ℕ) : α) < (i : α) + 1 := by push_cast; simp [v] at hclt; linarith
    have : c + Ins.card + τ < i + 1 := by exact_mod_cast this
    omega

end GoodL

/-! ## Heavy/light interleave -/

section Interleave

/-- 0-based source index of the `k`-th entry of the interleave of a sorted list of length `L`:
`IL(x) = (x_L, x_1, x_{L-1}, x_2, …)` (1-based), i.e. even `k ↦ L-1-k/2`, odd `k ↦ k/2`. -/
def ilIdx (L k : ℕ) : ℕ := if k % 2 = 0 then L - 1 - k / 2 else k / 2

lemma ilIdx_lt {L k : ℕ} (hk : k < L) : ilIdx L k < L := by
  unfold ilIdx; split <;> omega

/-- The last entry of the interleave is `x_{⌈L/2⌉}` (1-based), i.e. index `(L+1)/2 - 1`. -/
lemma ilIdx_last {L : ℕ} (hL : 0 < L) : ilIdx L (L - 1) = (L + 1) / 2 - 1 := by
  unfold ilIdx; split <;> omega

variable {β γ : Type*}

/-- Interleave of a length-`L` sequence `x : Fin L → β` (assumed sorted increasingly). -/
def ilF {L : ℕ} (x : Fin L → β) : Fin L → β := fun k => x ⟨ilIdx L k, ilIdx_lt k.2⟩

/-- Interleave of a list (assumed sorted increasingly). -/
def IL (l : List β) : List β := List.ofFn (ilF fun i : Fin l.length => l[i])

example : IL [1, 2, 3, 4, 5] = [5, 1, 4, 2, 3] := by decide
example : IL [1, 2, 3, 4] = [4, 1, 3, 2] := by decide

lemma IL_length (l : List β) : (IL l).length = l.length := by simp [IL]

/-- Last-element identity: `last(IL x) = x_{⌈L/2⌉}`. -/
theorem ilF_last {L : ℕ} (x : Fin L → β) (hL : 0 < L) :
    ilF x ⟨L - 1, by omega⟩ = x ⟨(L + 1) / 2 - 1, by omega⟩ := by
  simp only [ilF, ilIdx_last hL]

/-- List form of the last-element identity. -/
theorem IL_getLast (l : List β) (h : IL l ≠ []) :
    (IL l).getLast h = l[(l.length + 1) / 2 - 1]'(by
      have : 0 < l.length := by
        rcases l with _ | _
        · exact absurd rfl h
        · simp
      omega) := by
  have hpos : 0 < l.length := by
    rcases l with _ | _
    · exact absurd rfl h
    · simp
  rw [List.getLast_eq_getElem]
  simp [IL, ilF, ilIdx_last hpos]

/-- The `k`-th consecutive pair of the interleave, `k < L - 1`. -/
def ilPair {L : ℕ} (x : Fin L → β) (k : Fin (L - 1)) : β × β :=
  (ilF x ⟨k, by omega⟩, ilF x ⟨k + 1, by omega⟩)

variable [Preorder β]

/-- Core of Lemma `lem:interleave`(b): if `y_i ≥ x_{s+i}` and `x` is sorted, the interleave of `y`
dominates, entry by entry, the length-`L'` prefix of the interleave of `x`. -/
theorem ilF_dom_prefix {L' s : ℕ} {x : Fin (L' + s) → β} {y : Fin L' → β} (hx : ∀ i j : Fin (L' + s), (i : ℕ) ≤ j → x i ≤ x j)
    (hy : ∀ i : Fin L', x ⟨s + i, by omega⟩ ≤ y i) (k : Fin L') :
    ilF x ⟨k, by omega⟩ ≤ ilF y k := by
  have hk := k.2
  unfold ilF
  by_cases he : (k : ℕ) % 2 = 0
  · have h1 : ilIdx (L' + s) k = s + ilIdx L' k := by unfold ilIdx; rw [ite_eq_left he, ite_eq_left he]; omega
    refine le_of_eq_of_le ?_ (hy ⟨ilIdx L' k, ilIdx_lt hk⟩)
    congr 2
  · have h1 : ilIdx (L' + s) k = ilIdx L' k := by unfold ilIdx; rw [ite_eq_right he, ite_eq_right he]
    refine le_trans ?_ (hy ⟨ilIdx L' k, ilIdx_lt hk⟩)
    apply hx
    change ilIdx (L' + s) k ≤ s + ilIdx L' k
    omega

/-- Lemma `lem:interleave`(a): pointwise domination `x_i ≤ y_i` gives entrywise domination
of the interleaves. -/
theorem ilF_dom_same {L : ℕ} {x y : Fin L → β} (hy : ∀ i, x i ≤ y i) (k : Fin L) :
    ilF x k ≤ ilF y k := hy _

/-- Lemma `lem:interleave`(b), pair form: with `y_i ≥ x_{s+i}` and `x` sorted, there is an
injection `ψ` (an initial-segment embedding) from the pairs of `IL(y)` into the pairs of `IL(x)`
such that `g (pair_y k) ≥ g (pair_x (ψ k))` for every product-monotone `g`. -/
theorem il_pair_domination [Preorder γ] {L' s : ℕ} {x : Fin (L' + s) → β} {y : Fin L' → β}
    (hx : ∀ i j : Fin (L' + s), (i : ℕ) ≤ j → x i ≤ x j) (hy : ∀ i : Fin L', x ⟨s + i, by omega⟩ ≤ y i)
    (g : β → β → γ) (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') :
    ∃ ψ : Fin (L' - 1) → Fin (L' + s - 1), Function.Injective ψ ∧
      ∀ k, g (ilPair x (ψ k)).1 (ilPair x (ψ k)).2 ≤ g (ilPair y k).1 (ilPair y k).2 := by
  refine ⟨Fin.castLE (by omega), fun a b h => Fin.ext (by simpa using congrArg Fin.val h), fun k => ?_⟩
  have hk := k.2
  exact hg _ _ _ _ (ilF_dom_prefix hx hy ⟨k, by omega⟩) (ilF_dom_prefix hx hy ⟨k + 1, by omega⟩)

/-- Last-element lemma (P2): `last(IL y) = y_{⌈L'/2⌉} ≥ x_{⌈L/2⌉} = last(IL x)`. -/
theorem il_last_element {L' s : ℕ} {x : Fin (L' + s) → β} {y : Fin L' → β} (hx : ∀ i j : Fin (L' + s), (i : ℕ) ≤ j → x i ≤ x j)
    (hy : ∀ i : Fin L', x ⟨s + i, by omega⟩ ≤ y i) (hL' : 0 < L') :
    ilF x ⟨L' + s - 1, by omega⟩ ≤ ilF y ⟨L' - 1, by omega⟩ := by
  rw [ilF_last x (by omega), ilF_last y hL']
  refine le_trans ?_ (hy _)
  apply hx
  change (L' + s + 1) / 2 - 1 ≤ s + ((L' + 1) / 2 - 1)
  omega

end Interleave

end Erdos883
