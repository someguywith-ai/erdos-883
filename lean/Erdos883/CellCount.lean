import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Cell Lemma, counting toolbox (F2)

Elementary counting facts used by the Cell Lemma (`CellLemma.lean`):

* `card_spaced_lt` : points `P0 + b/q` of spacing `1/q` in a half-open interval `[α, β)` number
  fewer than `(β - α) q + 1`;
* `card_tail_le`   : points `P0 + b/q`, `b < n`, with `α ≤ P0 + b/q` number at most
  `max 0 (n - (α - P0) q)`;
* `run_sum`        : the per-run count of U3's Step 3: if every block of consecutive cells
  `[s, t)` holds fewer than `(t - s) θ + 1` points, the points lying in a selected set `S` of
  cells number at most `θ |S| + #(maximal runs of S)`.

Everything is over an arbitrary linearly ordered field `𝕜` (in practice `ℚ`).
-/

namespace Erdos883
namespace Cell

open Finset

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Points of spacing `1/q` in a half-open interval of length `β - α`. -/
theorem card_spaced_lt (P0 q α β : 𝕜) (hq : 0 < q) (hαβ : α ≤ β) (n : ℕ) :
    (((range n).filter (fun b : ℕ => α ≤ P0 + b / q ∧ P0 + b / q < β)).card : 𝕜)
      < (β - α) * q + 1 := by
  set T := (range n).filter (fun b : ℕ => α ≤ P0 + b / q ∧ P0 + b / q < β) with hT
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]; simp only [card_empty, Nat.cast_zero]
    have : 0 ≤ (β - α) * q := mul_nonneg (by linarith) hq.le
    linarith
  · obtain ⟨b1, hb1, hmin⟩ : ∃ b1 ∈ T, ∀ x ∈ T, b1 ≤ x :=
      ⟨T.min' h, T.min'_mem h, fun x hx => T.min'_le x hx⟩
    obtain ⟨b2, hb2, hmax⟩ : ∃ b2 ∈ T, ∀ x ∈ T, x ≤ b2 :=
      ⟨T.max' h, T.max'_mem h, fun x hx => T.le_max' x hx⟩
    have hsub : T ⊆ Icc b1 b2 := fun x hx => mem_Icc.mpr ⟨hmin x hx, hmax x hx⟩
    have hc : T.card ≤ b2 + 1 - b1 := by simpa using card_le_card hsub
    have hle : b1 ≤ b2 := hmin _ hb2
    rw [hT, mem_filter] at hb1 hb2
    have h1 : ((b2 : ℕ) : 𝕜) / q - ((b1 : ℕ) : 𝕜) / q < β - α := by
      linarith [hb1.2.1, hb2.2.2]
    rw [← sub_div, div_lt_iff₀ hq] at h1
    have h3 : (T.card : 𝕜) ≤ ((b2 : ℕ) : 𝕜) - ((b1 : ℕ) : 𝕜) + 1 := by
      have h4 : T.card + b1 ≤ b2 + 1 := by omega
      have : ((T.card + b1 : ℕ) : 𝕜) ≤ ((b2 + 1 : ℕ) : 𝕜) := by exact_mod_cast h4
      push_cast at this; linarith
    linarith

/-- Points of spacing `1/q` above a threshold. -/
theorem card_tail_le (P0 q α : 𝕜) (hq : 0 < q) (n : ℕ) :
    (((range n).filter (fun b : ℕ => α ≤ P0 + b / q)).card : 𝕜)
      ≤ max 0 ((n : 𝕜) - (α - P0) * q) := by
  set T := (range n).filter (fun b : ℕ => α ≤ P0 + b / q) with hT
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · obtain ⟨b1, hb1, hmin⟩ : ∃ b1 ∈ T, ∀ x ∈ T, b1 ≤ x :=
      ⟨T.min' h, T.min'_mem h, fun x hx => T.min'_le x hx⟩
    have hsub : T ⊆ Ico b1 n := fun x hx => by
      have h1 := hmin x hx
      rw [hT, mem_filter, mem_range] at hx
      exact mem_Ico.mpr ⟨h1, hx.1⟩
    have hc : T.card ≤ n - b1 := by simpa using card_le_card hsub
    rw [hT, mem_filter, mem_range] at hb1
    have h1 : α - P0 ≤ ((b1 : ℕ) : 𝕜) / q := by linarith [hb1.2]
    rw [le_div_iff₀ hq] at h1
    refine le_max_of_le_right ?_
    have : ((T.card + b1 : ℕ) : 𝕜) ≤ (n : 𝕜) := by exact_mod_cast (by omega : T.card + b1 ≤ n)
    push_cast at this; linarith

/-- Cell index of a position `x` in cells of width `w`: the least `a` with `x < (a+1) w`,
capped at `M` (a floor-free `min M ⌊x/w⌋`). -/
noncomputable def cellIdx (w x : 𝕜) (M : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨M, Or.inr rfl⟩ : ∃ a : ℕ, x < ((a : 𝕜) + 1) * w ∨ a = M)

theorem cellIdx_le (w x : 𝕜) (M : ℕ) : cellIdx w x M ≤ M := by
  classical
  unfold cellIdx
  exact Nat.find_min' _ (Or.inr rfl)

theorem lt_of_cellIdx_lt {w x : 𝕜} {M : ℕ} (h : cellIdx w x M < M) :
    x < ((cellIdx w x M : ℕ) + 1) * w := by
  classical
  have hs := Nat.find_spec (⟨M, Or.inr rfl⟩ : ∃ a : ℕ, x < ((a : 𝕜) + 1) * w ∨ a = M)
  unfold cellIdx at h ⊢
  rcases hs with hs | hs
  · convert hs
  · exact absurd hs (by convert h.ne)

theorem le_of_lt_cellIdx {w x : 𝕜} {M a : ℕ} (h : a < cellIdx w x M) :
    ((a : 𝕜) + 1) * w ≤ x := by
  classical
  unfold cellIdx at h
  have := Nat.find_min _ h
  simp only [not_or, not_lt] at this
  exact this.1

/-- `s ≤ cell(x) ↔ s w ≤ x` (for `x ≥ 0`, `w > 0`, `s ≤ M`). -/
theorem le_cellIdx_iff {w x : 𝕜} {M s : ℕ} (hw : 0 < w) (hx : 0 ≤ x) (hsM : s ≤ M) :
    s ≤ cellIdx w x M ↔ (s : 𝕜) * w ≤ x := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0; simpa using hx
    · have := le_of_lt_cellIdx (a := s - 1) (M := M) (w := w) (x := x) (by omega)
      have hc : ((s - 1 : ℕ) : 𝕜) + 1 = s := by rw [Nat.cast_sub hpos]; push_cast; ring
      rwa [hc] at this
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have h1 := lt_of_cellIdx_lt (lt_of_lt_of_le hlt hsM)
    have h2 : ((cellIdx w x M : ℕ) : 𝕜) + 1 ≤ s := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_right h2 hw.le
    linarith

/-- `cell(x) < t ↔ x < t w` (for `x ≥ 0`, `w > 0`, `t ≤ M`). -/
theorem cellIdx_lt_iff {w x : 𝕜} {M t : ℕ} (hw : 0 < w) (hx : 0 ≤ x) (htM : t ≤ M) :
    cellIdx w x M < t ↔ x < (t : 𝕜) * w := by
  rw [← not_le, le_cellIdx_iff hw hx htM, not_le]

/-- Run starts of `S` below `n`: elements `a < n` of `S` with `a = 0` or `a - 1 ∉ S`. -/
def runStartsBelow (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter (fun a => a < n ∧ (a = 0 ∨ a - 1 ∉ S))

/-- **Per-run count** (U3 Step 3). `h a` is the number of points in cell `a`; any block of
consecutive cells `[s, t)` holds fewer than `(t - s) θ + 1` points. Then the points in the cells
of `S` below `n` number at most `θ · |S ∩ [0,n)| + #(run starts of S below n)`. -/
theorem run_sum (S : Finset ℕ) (h : ℕ → ℕ) (θ : 𝕜) :
    ∀ n : ℕ, (∀ s t : ℕ, s ≤ t → t ≤ n →
        (((∑ a ∈ Ico s t, h a : ℕ)) : 𝕜) < ((t : 𝕜) - s) * θ + 1) →
      (((∑ a ∈ S.filter (· < n), h a : ℕ)) : 𝕜) ≤
        θ * (S.filter (· < n)).card + (runStartsBelow S n).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H
  rcases n with _ | m
  · simp [runStartsBelow]
  · by_cases hm : m ∈ S
    · have hex : ∃ s, ∀ a, s ≤ a → a ≤ m → a ∈ S :=
        ⟨m, fun a h1 h2 => by rwa [le_antisymm h2 h1]⟩
      classical
      set s := Nat.find hex with hsdef
      have hs : ∀ a, s ≤ a → a ≤ m → a ∈ S := Nat.find_spec hex
      have hsm : s ≤ m := Nat.find_min' hex (fun a h1 h2 => by rwa [le_antisymm h2 h1])
      have hstart : s = 0 ∨ s - 1 ∉ S := by
        rcases Nat.eq_zero_or_pos s with h0 | hpos
        · exact Or.inl h0
        · right; intro hmem
          have := Nat.find_min hex (show s - 1 < s by omega)
          apply this
          intro a h1 h2
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · rw [← h]; exact hmem
          · exact hs a (by omega) h2
      have e1 : S.filter (· < m + 1) = S.filter (· < s) ∪ Ico s (m + 1) := by
        ext a
        simp only [mem_filter, mem_union, mem_Ico]
        constructor
        · rintro ⟨ha, ham⟩
          by_cases has : a < s
          · exact Or.inl ⟨ha, has⟩
          · exact Or.inr ⟨by omega, ham⟩
        · rintro (⟨ha, has⟩ | ⟨h1, h2⟩)
          · exact ⟨ha, by omega⟩
          · exact ⟨hs a h1 (by omega), h2⟩
      have hd1 : Disjoint (S.filter (· < s)) (Ico s (m + 1)) := by
        rw [disjoint_left]
        intro a ha ha'
        simp only [mem_filter, mem_Ico] at ha ha'
        omega
      have e2 : runStartsBelow S (m + 1) = insert s (runStartsBelow S s) := by
        ext a
        simp only [runStartsBelow, mem_filter, mem_insert]
        constructor
        · rintro ⟨ha, ham, hst⟩
          by_cases has : a < s
          · exact Or.inr ⟨ha, has, hst⟩
          · left
            by_contra hne
            have h1 : s < a := by omega
            rcases hst with h0 | hn
            · omega
            · exact hn (hs (a - 1) (by omega) (by omega))
        · rintro (rfl | ⟨ha, has, hst⟩)
          · exact ⟨hs s le_rfl hsm, by omega, hstart⟩
          · exact ⟨ha, by omega, hst⟩
      have hns : s ∉ runStartsBelow S s := by simp [runStartsBelow]
      rw [e1, sum_union hd1, card_union_of_disjoint hd1, e2, card_insert_of_notMem hns]
      have h1 := ih s (by omega) (fun s' t' h1 h2 => H s' t' h1 (by omega))
      have h2 := H s (m + 1) (by omega) le_rfl
      simp only [Nat.card_Ico]
      have hc : (((m + 1 - s : ℕ)) : 𝕜) = (m : 𝕜) + 1 - s := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at h1 h2 ⊢
      rw [hc]
      have : θ * (((S.filter (· < s)).card : 𝕜) + ((m : 𝕜) + 1 - s)) =
          θ * ((S.filter (· < s)).card : 𝕜) + ((m : 𝕜) + 1 - s) * θ := by ring
      rw [this]
      linarith
    · have e1 : S.filter (· < m + 1) = S.filter (· < m) := by
        apply filter_congr
        intro a ha
        constructor
        · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact h
          · exact absurd (h ▸ ha) hm
        · intro h; omega
      have e2 : runStartsBelow S (m + 1) = runStartsBelow S m := by
        unfold runStartsBelow
        apply filter_congr
        intro a ha
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact h
          · exact absurd (h ▸ ha) hm
        · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
      rw [e1, e2]
      exact ih m (by omega) (fun s' t' h1 h2 => H s' t' h1 (by omega))

end Cell
end Erdos883
