import Erdos883.AsymBoxCertL
import Erdos883.AsymBoxModel

/-! # BoxCertificates infrastructure (G5), part V: `Box.VALS = VALSlit`

Without evaluating `insertionSort` in the kernel (> 8 GB): `VALS` and `VALSlit` are strictly
value-sorted with positive masses and have the same mass function `gsum` (`VALS` by
`vals_gsum`; `VALSlit` is `mergeEq` of a fuelled merge sort of `SIGlit = sigPairs`, kernel-checked
in `AsymBoxCertL`), and such a list is determined by its mass function (`gsum_unique`). -/

namespace Erdos883.AsymBoxCert

open Erdos883.Asym Erdos883.AsymSound Erdos883.AsymBoxG

theorem adjOK_sound : ∀ L : List (ℚ × ℚ), adjOK L = true → SortedV L ∧ ∀ p ∈ L, 0 < p.2
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [a], h => by
    simp only [adjOK, decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _, by simpa using h⟩
  | a :: b :: l, h => by
    simp only [adjOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, ha⟩, hr⟩ := h
    obtain ⟨hs, hp⟩ := adjOK_sound (b :: l) hr
    refine ⟨List.Pairwise.cons ?_ hs, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hab
      · exact lt_trans hab ((List.pairwise_cons.1 hs).1 c hc)
    · intro p hp'
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact ha
      · exact hp p hp'

/-! ## A strictly sorted list with positive masses is determined by its mass function -/

lemma gsum_pos_of {v m : ℚ} {r : List (ℚ × ℚ)} (hm : 0 < m) (hr : ∀ p ∈ r, 0 < p.2) {y : ℚ}
    (hy : v < y) : 0 < gsum ((v, m) :: r) y := by
  rw [gsum_cons, if_pos hy]
  have := gsum_nonneg (fun p hp => (hr p hp).le) y (L := r)
  simp only; linarith

lemma gsum_zero_head {v m : ℚ} {r : List (ℚ × ℚ)} (hs : SortedV ((v, m) :: r)) :
    gsum ((v, m) :: r) v = 0 :=
  gsum_eq_zero (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_rfl
    · exact ((List.pairwise_cons.1 hs).1 p hp).le)

/-- A point strictly above `v` and at most every value of `r`. -/
def above (v : ℚ) (r : List (ℚ × ℚ)) : ℚ := match r with
  | [] => v + 1
  | p :: _ => p.1

lemma above_spec {v m : ℚ} {r : List (ℚ × ℚ)} (hs : SortedV ((v, m) :: r)) :
    v < above v r ∧ ∀ p ∈ r, above v r ≤ p.1 := by
  have h1 := (List.pairwise_cons.1 hs).1
  cases r with
  | nil => exact ⟨by simp [above], by simp⟩
  | cons p r =>
    have h2 := (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1
    refine ⟨h1 p (by simp), fun p' hp' => ?_⟩
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact le_rfl
    · exact (h2 p' hp').le

theorem gsum_unique : ∀ (L₁ L₂ : List (ℚ × ℚ)), SortedV L₁ → SortedV L₂ →
    (∀ p ∈ L₁, 0 < p.2) → (∀ p ∈ L₂, 0 < p.2) → (∀ y, gsum L₁ y = gsum L₂ y) → L₁ = L₂
  | [], [], _, _, _, _, _ => rfl
  | [], (w, n) :: r, _, _, _, h2, h => by
    have := gsum_pos_of (r := r) (h2 (w, n) (by simp)) (fun p hp => h2 p (by simp [hp]))
      (show w < w + 1 by linarith)
    rw [← h] at this; exact absurd this (by simp [gsum_nil])
  | (v, m) :: r, [], _, _, h1, _, h => by
    have := gsum_pos_of (r := r) (h1 (v, m) (by simp)) (fun p hp => h1 p (by simp [hp]))
      (show v < v + 1 by linarith)
    rw [h] at this; exact absurd this (by simp [gsum_nil])
  | (v, m) :: r₁, (w, n) :: r₂, hs1, hs2, h1, h2, h => by
    have hp1 : ∀ p ∈ r₁, 0 < p.2 := fun p hp => h1 p (by simp [hp])
    have hp2 : ∀ p ∈ r₂, 0 < p.2 := fun p hp => h2 p (by simp [hp])
    have hm := h1 (v, m) (by simp)
    have hn := h2 (w, n) (by simp)
    have hvw : v = w := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := gsum_pos_of hm hp1 hlt
        rw [h, gsum_zero_head hs2] at this; exact lt_irrefl _ this
      · have := gsum_pos_of hn hp2 hlt
        rw [← h, gsum_zero_head hs1] at this; exact lt_irrefl _ this
    subst hvw
    obtain ⟨a1, b1⟩ := above_spec hs1
    obtain ⟨a2, b2⟩ := above_spec hs2
    set z := min (above v r₁) (above v r₂)
    have hz : v < z := lt_min a1 a2
    have e1 : gsum r₁ z = 0 := gsum_eq_zero (fun p hp => le_trans (min_le_left _ _) (b1 p hp))
    have e2 : gsum r₂ z = 0 := gsum_eq_zero (fun p hp => le_trans (min_le_right _ _) (b2 p hp))
    have hz' := h z
    rw [gsum_cons, gsum_cons, if_pos hz, if_pos hz, e1, e2] at hz'
    simp only [add_zero] at hz'
    subst hz'
    have hr : ∀ y, gsum r₁ y = gsum r₂ y := by
      intro y
      have := h y
      rw [gsum_cons, gsum_cons] at this
      simp only at this
      linarith
    rw [gsum_unique r₁ r₂ (List.pairwise_cons.1 hs1).2 (List.pairwise_cons.1 hs2).2 hp1 hp2 hr]

/-! ## `Box.VALS = VALSlit` -/

theorem mergeEq_pos : ∀ (L : List (ℚ × ℚ)), (∀ p ∈ L, 0 < p.2) → ∀ p ∈ Box.mergeEq L, 0 < p.2
  | [], _, p, hp => by simp [Box.mergeEq] at hp
  | (v, m) :: r, h0, p, hp => by
    have hm : 0 < m := h0 (v, m) (by simp)
    have ih := mergeEq_pos r (fun q hq => h0 q (by simp [hq]))
    rw [mergeEq_cons] at hp
    rcases hr : Box.mergeEq r with _ | ⟨⟨v', m'⟩, r'⟩
    · rw [hr] at hp
      simp only [List.mem_singleton] at hp
      subst hp; exact hm
    · rw [hr] at hp ih
      have hm' := ih (v', m') (by simp)
      simp only at hp
      split_ifs at hp with hv
      · rcases List.mem_cons.1 hp with rfl | hp
        · simp only; linarith
        · exact ih p (List.mem_cons_of_mem _ hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact hm
        · exact ih p hp

theorem VALS_pos : ∀ p ∈ Box.VALS, 0 < p.2 := by
  unfold Box.VALS
  apply mergeEq_pos
  intro p hp
  rw [List.mem_insertionSort, sig_eq] at hp
  have := SIGlit_pos
  rw [List.all_eq_true] at this
  simpa using this p hp

theorem VALS_eq : Box.VALS = VALSlit := by
  obtain ⟨_, _, _, hS, _⟩ := vals_shape
  obtain ⟨hSl, hPl⟩ := adjOK_sound _ adjOK_VALSlit
  apply gsum_unique _ _ hS hSl VALS_pos hPl
  intro y
  rw [vals_gsum, sig_eq, ← msort_eq, mergeEq_gsum]
  exact (gsum_perm (Mid.msortF_perm _ 12 SIGlit) y).symm

end Erdos883.AsymBoxCert
