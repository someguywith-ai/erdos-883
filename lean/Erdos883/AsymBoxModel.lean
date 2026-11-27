import Erdos883.AsymSoundModel

/-!
# BoxSound (G3), part 0: P1's exact CRT model `Box.Qm`/`Box.Fm` as a valid `Mid.Model`

`Box.VALS = mergeEq (insertionSort sigPairs)` is never evaluated here. Its shape (strictly
increasing values, head value `1/2`, values in `[1/2, 9/10]`, nonnegative masses) and the mass
identity `gsum VALS y = gsum sigPairs y` are proved **abstractly** (sortedness and permutation of
`insertionSort`, invariants of `mergeEq`). With G1's CRT count bounds this gives:

* `Qm_eq_Qr` : `Box.Qm a tot s = Qr a tot s (9/10) VALS 0` (G1's table quantile);
* `mdlB c` : the model `⟨c.QU, c.QT, c.FmU, c.FmT⟩` of a box context `c : Box.Ctx`;
* `mdlB_valid` : `ModelValid I (mdlB c)` on every interval `I` with `0 < N₁`, `N₂ < P7`,
  provided `533·u₁ ≤ c.aU` and `400·u₁ ≤ c.aT` (true for `c.u = u₁` and P1's constants).
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Asym Erdos883.Mid Erdos883.AsymSound

/-! ## Membership in `tab` -/

theorem mem_tab_iff {α : Type*} (ps : List ℕ) (h : Finset ℕ → α) {x : α} (hx : x ∈ tab ps h) :
    ∃ S ⊆ ps.toFinset, h S = x := by
  induction ps generalizing h with
  | nil =>
    simp only [tab, List.mem_singleton] at hx
    exact ⟨∅, empty_subset _, hx.symm⟩
  | cons p ps ih =>
    simp only [tab, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨S, hS, rfl⟩ := ih h hx
      exact ⟨S, hS.trans (by simp), rfl⟩
    · obtain ⟨S, hS, rfl⟩ := ih (fun S => h (insert p S)) hx
      exact ⟨insert p S, insert_subset (by simp) (hS.trans (by simp)), rfl⟩

/-! ## `mergeEq` invariants -/

lemma mergeEq_cons (v m : ℚ) (r : List (ℚ × ℚ)) :
    Box.mergeEq ((v, m) :: r) =
      (match Box.mergeEq r with
        | [] => [(v, m)]
        | (v', m') :: r' => if v = v' then (v, m + m') :: r' else (v, m) :: (v', m') :: r') := rfl

theorem mergeEq_gsum : ∀ (L : List (ℚ × ℚ)) (y : ℚ), gsum (Box.mergeEq L) y = gsum L y
  | [], _ => rfl
  | (v, m) :: r, y => by
    have ih := mergeEq_gsum r y
    rw [mergeEq_cons, gsum_cons]
    rcases hr : Box.mergeEq r with _ | ⟨⟨v', m'⟩, r'⟩
    · rw [hr] at ih; simp only; rw [gsum_cons, ← ih]
    · rw [hr, gsum_cons] at ih
      simp only at ih ⊢
      by_cases hv : v = v'
      · rw [if_pos hv, gsum_cons, ← ih]
        subst hv
        simp only
        split_ifs <;> ring
      · rw [if_neg hv, gsum_cons, gsum_cons, ← ih]

/-- Every entry of `mergeEq L` has the value of some entry of `L` and a nonnegative mass. -/
theorem mergeEq_mem : ∀ (L : List (ℚ × ℚ)), (∀ p ∈ L, 0 ≤ p.2) →
    ∀ p ∈ Box.mergeEq L, (∃ p' ∈ L, p'.1 = p.1) ∧ 0 ≤ p.2
  | [], _, p, hp => by simp [Box.mergeEq] at hp
  | (v, m) :: r, h0, p, hp => by
    have hm : 0 ≤ m := h0 (v, m) (by simp)
    have ih := mergeEq_mem r (fun q hq => h0 q (by simp [hq]))
    rw [mergeEq_cons] at hp
    rcases hr : Box.mergeEq r with _ | ⟨⟨v', m'⟩, r'⟩
    · rw [hr] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨⟨(v, m), by simp, rfl⟩, hm⟩
    · rw [hr] at hp ih
      have hm' := (ih (v', m') (by simp)).2
      simp only at hp
      split_ifs at hp with hv
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨⟨(v, m), by simp, rfl⟩, by simp only; linarith⟩
        · obtain ⟨⟨p', hp', e⟩, hp0⟩ := ih p (List.mem_cons_of_mem _ hp)
          exact ⟨⟨p', List.mem_cons_of_mem _ hp', e⟩, hp0⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨⟨(v, m), by simp, rfl⟩, hm⟩
        · obtain ⟨⟨p', hp', e⟩, hp0⟩ := ih p hp
          exact ⟨⟨p', List.mem_cons_of_mem _ hp', e⟩, hp0⟩

/-- Every value of `L` occurs in `mergeEq L`. -/
theorem mem_mergeEq : ∀ (L : List (ℚ × ℚ)), ∀ p ∈ L, ∃ p' ∈ Box.mergeEq L, p'.1 = p.1
  | [], p, hp => by simp at hp
  | (v, m) :: r, p, hp => by
    have ih := mem_mergeEq r
    rw [mergeEq_cons]
    rcases hr : Box.mergeEq r with _ | ⟨⟨v', m'⟩, r'⟩
    · rw [hr] at ih
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨(v, m), by simp, rfl⟩
      · obtain ⟨p', hp', _⟩ := ih p hp; simp at hp'
    · rw [hr] at ih
      simp only
      split_ifs with hv
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨(v, m + m'), by simp, rfl⟩
        · obtain ⟨p', hp', e⟩ := ih p hp
          rcases List.mem_cons.1 hp' with rfl | hp'
          · exact ⟨(v, m + m'), by simp, by rw [← e]; exact hv⟩
          · exact ⟨p', List.mem_cons_of_mem _ hp', e⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨(v, m), by simp, rfl⟩
        · obtain ⟨p', hp', e⟩ := ih p hp
          exact ⟨p', List.mem_cons_of_mem _ hp', e⟩

/-- `mergeEq` of a value-sorted list with nonnegative masses is strictly value-sorted. -/
theorem mergeEq_sorted : ∀ (L : List (ℚ × ℚ)), L.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ p ∈ L, 0 ≤ p.2) → SortedV (Box.mergeEq L)
  | [], _, _ => List.Pairwise.nil
  | (v, m) :: r, hs, h0 => by
    have hs' := (List.pairwise_cons.1 hs)
    have h0' : ∀ p ∈ r, 0 ≤ p.2 := fun q hq => h0 q (by simp [hq])
    have ih := mergeEq_sorted r hs'.2 h0'
    have hge : ∀ p ∈ Box.mergeEq r, v ≤ p.1 := by
      intro p hp
      obtain ⟨⟨p', hp', e⟩, _⟩ := mergeEq_mem r h0' p hp
      rw [← e]; exact hs'.1 p' hp'
    rw [mergeEq_cons]
    rcases hr : Box.mergeEq r with _ | ⟨⟨v', m'⟩, r'⟩
    · exact List.pairwise_singleton _ _
    · rw [hr] at ih hge
      simp only
      have ih' := List.pairwise_cons.1 ih
      split_ifs with hv
      · subst hv
        refine List.Pairwise.cons (fun q hq => ih'.1 q hq) ih'.2
      · have hlt : v < v' := lt_of_le_of_ne (hge (v', m') (by simp)) hv
        refine List.Pairwise.cons ?_ ih
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hlt
        · exact lt_trans hlt (ih'.1 q hq)

/-! ## The shape of `VALS` -/

lemma gsum_perm {L L' : List (ℚ × ℚ)} (h : L.Perm L') (y : ℚ) : gsum L y = gsum L' y := by
  unfold gsum
  exact ((h.filter _).map _).sum_eq

lemma sigPairs_mem {p : ℚ × ℚ} (hp : p ∈ Box.sigPairs) :
    1 / 2 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ 0 ≤ p.2 := by
  obtain ⟨S, hS, rfl⟩ := mem_tab_iff _ _ hp
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_, ?_⟩
  · have := rhoS_le_one S; linarith
  · unfold Asym.dens
    apply mul_nonneg
    · exact prod_nonneg (fun p _ => by positivity)
    · apply prod_nonneg
      intro p hp
      have hpP : p ∈ P31 := (mem_sdiff.1 hp).1
      have h5 : (5 : ℚ) ≤ p := by
        have : 5 ≤ p := by
          simp only [P31, ps31, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
            mem_singleton] at hpP
          omega
        exact_mod_cast this
      have : 1 / (p : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith

lemma rhoS_P31 : 9 / 10 * rhoS (ps31.toFinset) ≤ 1 / 2 := by
  simp only [rhoS, ps31, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  norm_num

lemma half_mem_sigPairs : ∃ p ∈ Box.sigPairs, p.1 = 1 / 2 := by
  refine ⟨_, mem_tab ps31 (fun S => (max (1 / 2) (9 / 10 * Sieve.rhoS S), dens S))
    (subset_refl ps31.toFinset), ?_⟩
  exact max_eq_left rhoS_P31

theorem vals_gsum (y : ℚ) : gsum Box.VALS y = gsum Box.sigPairs y := by
  unfold Box.VALS
  rw [mergeEq_gsum]
  exact gsum_perm (List.perm_insertionSort _ _) y

theorem vals_shape : ∃ m0 r, Box.VALS = ((1 / 2 : ℚ), m0) :: r ∧ SortedV Box.VALS ∧
    (∀ p ∈ Box.VALS, 0 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ 0 ≤ p.2) := by
  have hperm := List.perm_insertionSort (fun a b : ℚ × ℚ => a.1 ≤ b.1) Box.sigPairs
  have hmemI : ∀ p ∈ Box.sigPairs.insertionSort (fun a b => a.1 ≤ b.1),
      1 / 2 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ 0 ≤ p.2 := fun p hp => sigPairs_mem (hperm.subset hp)
  have : Std.Total (fun a b : ℚ × ℚ => a.1 ≤ b.1) := ⟨fun a b => le_total _ _⟩
  have : IsTrans (ℚ × ℚ) (fun a b => a.1 ≤ b.1) := ⟨fun a b c h1 h2 => le_trans h1 h2⟩
  have hsrt := List.pairwise_insertionSort (fun a b : ℚ × ℚ => a.1 ≤ b.1) Box.sigPairs
  have hS : SortedV Box.VALS := mergeEq_sorted _ hsrt (fun p hp => (hmemI p hp).2.2)
  have hall : ∀ p ∈ Box.VALS, 1 / 2 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ 0 ≤ p.2 := by
    intro p hp
    obtain ⟨⟨p', hp', e⟩, h0⟩ := mergeEq_mem _ (fun p hp => (hmemI p hp).2.2) p hp
    have := hmemI p' hp'
    rw [e] at this
    exact ⟨this.1, this.2.1, h0⟩
  obtain ⟨ph, hph, hph1⟩ := half_mem_sigPairs
  obtain ⟨p2, hp2, e2⟩ := mem_mergeEq _ ph (hperm.symm.subset hph)
  have hp2V : p2 ∈ Box.VALS := hp2
  rcases hV : Box.VALS with _ | ⟨p0, r⟩
  · rw [hV] at hp2V; simp at hp2V
  · rw [hV] at hp2V hS hall
    have hp0 : p0.1 = 1 / 2 := by
      rcases List.mem_cons.1 hp2V with rfl | h
      · rw [e2, hph1]
      · have h1 := (List.pairwise_cons.1 hS).1 p2 h
        have h2 := (hall p0 (by simp)).1
        rw [e2, hph1] at h1
        linarith
    refine ⟨p0.2, r, ?_, hS, fun p hp => ⟨by linarith [(hall p hp).1], (hall p hp).2⟩⟩
    rw [← hp0]

/-! ## `Box.Qm` is the table quantile of `VALS` -/

theorem Qm_eq_Qr (a tot s : ℚ) : Box.Qm a tot s = Qr a tot s (9 / 10) Box.VALS 0 := by
  unfold Box.Qm
  generalize Box.VALS = L
  generalize hacc : (0 : ℚ) = acc
  clear hacc
  induction L generalizing acc with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨v, m⟩ := p
    simp only [Box.cumL, List.find?_cons, Qr]
    by_cases h : s ≤ a + (acc + tot * m)
    · simp [h]
    · simp only [h, decide_false]
      exact ih (acc + tot * m)

/-! ## Validity -/

theorem Qr_valid' {VL : List (ℚ × ℚ)}
    (hsh : ∃ m0 r, VL = ((1 / 2 : ℚ), m0) :: r ∧ SortedV VL ∧
      (∀ p ∈ VL, 0 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ 0 ≤ p.2)) {a tot q : ℚ} (hq : 0 < q)
    (ha : 0 ≤ a) (htot : 0 ≤ tot) (cnt : ℚ → ℚ) (h0 : cnt (1 / 2) = 0)
    (hc : ∀ y, 1 / 2 < y → cnt y ≤ q * (a + tot * gsum VL y)) (s : ℚ) :
    cnt (Qr a tot s (9 / 10) VL 0) < max 1 (s * q) := by
  obtain ⟨m0, r, rfl, hS, hall⟩ := hsh
  have hm0 : 0 ≤ m0 := (hall ((1 / 2 : ℚ), m0) List.mem_cons_self).2.2
  unfold Qr
  by_cases h : s ≤ a + (0 + tot * m0)
  · rw [if_pos h, h0]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
  · rw [if_neg h]
    push Not at h
    have hlt : ∀ q ∈ r, (1 / 2 : ℚ) < q.1 := (List.pairwise_cons.1 hS).1
    have := Qr_count (a := a) (s := s) (d := 9 / 10) cnt hq htot r (0 + tot * m0) (1 / 2) (List.pairwise_cons.1 hS).2
      (fun p hp => (hall p (by simp [hp])).2.2) hlt (fun p hp => (hall p (by simp [hp])).2.1)
      (by norm_num) (by linarith) (by
        intro y hy
        rcases eq_or_lt_of_le hy with rfl | hy'
        · rw [h0]
          have h1 := gsum_nonneg (fun p hp => (hall p (by simp [hp])).2.2) (1 / 2 : ℚ) (L := r)
          have : 0 ≤ a + (0 + tot * m0) + tot * gsum r (1 / 2) := by
            have := mul_nonneg htot hm0; have := mul_nonneg htot h1; linarith
          exact mul_nonneg hq.le this
        · have h1 := hc y hy'
          have h2 := gsum_cons_le (p := ((1 / 2 : ℚ), m0)) hm0 r y
          have h3 : tot * gsum ((1 / 2, m0) :: r) y ≤ tot * (m0 + gsum r y) :=
            mul_le_mul_of_nonneg_left h2 htot
          nlinarith)
    rw [mul_comm q s] at this
    exact lt_of_lt_of_le this (le_max_right _ _)

theorem cnt_U_le' {n : ℕ} (hn : n < 37182145) (hn0 : 0 < n) {aU : ℚ}
    (haU : 533 * (6 / (n : ℚ)) ≤ aU) {y : ℚ} (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aU + 2 * gsum Box.VALS y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_sub hn Uc ht
  have h2 := crt_units_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  rw [vals_gsum]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (533 : ℚ) ≤ (n : ℚ) / 6 * aU := by
    have := mul_le_mul_of_nonneg_left haU (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (533 * (6 / n)) = 533 by field_simp] at this
    exact this
  nlinarith

theorem cnt_T_le' {n : ℕ} (hn : n < 37182145) (hn0 : 0 < n) {aT : ℚ}
    (haT : 400 * (6 / (n : ℚ)) ≤ aT) {y : ℚ} (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aT + 1 * gsum Box.VALS y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_sub hn Tc ht
  have h2 := crt_T_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  rw [vals_gsum]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (400 : ℚ) ≤ (n : ℚ) / 6 * aT := by
    have := mul_le_mul_of_nonneg_left haT (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (400 * (6 / n)) = 400 by field_simp] at this
    exact this
  nlinarith

/-- The model of a box context: P1's quantiles and masses. -/
def mdlB (c : Box.Ctx) : Model := ⟨c.QU, c.QT, c.FmU, c.FmT⟩

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
/-- **P1's CRT model is valid on every interval below `P7`.** -/
theorem mdlB_valid (c : Box.Ctx) {I : Iv} (hN1 : 0 < I.N1) (hN2 : I.N2 < 37182145)
    (haU : 533 * I.u1 ≤ c.aU) (haT : 400 * I.u1 ≤ c.aT) : ModelValid I (mdlB c) := by
  obtain ⟨m0, r, hVL, hS, hall⟩ := vals_shape
  have hsh := vals_shape
  have hv0 : ∀ p ∈ Box.VALS, 0 ≤ p.1 := fun p hp => (hall p hp).1
  have hvd : ∀ p ∈ Box.VALS, p.1 ≤ 9 / 10 := fun p hp => (hall p hp).2.1
  have hu1 : 0 ≤ I.u1 := by unfold Iv.u1; positivity
  have eU : ∀ s, (mdlB c).QU s = Qr c.aU 2 s (9 / 10) Box.VALS 0 := fun s => by
    show Box.Qm c.aU 2 s = _; exact Qm_eq_Qr _ _ _
  have eT : ∀ s, (mdlB c).QT s = Qr c.aT 1 s (9 / 10) Box.VALS 0 := fun s => by
    show Box.Qm c.aT 1 s = _; exact Qm_eq_Qr _ _ _
  have haU0 : 0 ≤ c.aU := le_trans (by positivity) haU
  have haT0 : 0 ≤ c.aT := le_trans (by positivity) haT
  refine ⟨fun s => ?_, fun s s' hss => ?_, fun s => ?_, fun s s' hss => ?_, ?_⟩
  · rw [eU]; exact Qr_nonneg (by norm_num) hv0 0
  · exact (eU s).trans_le ((Qr_mono hS hvd 0 s s' hss).trans_eq (eU s').symm)
  · rw [eT]; exact Qr_nonneg (by norm_num) hv0 0
  · exact (eT s).trans_le ((Qr_mono hS hvd 0 s s' hss).trans_eq (eT s').symm)
  intro n hn
  have hnP : n < 37182145 := lt_of_le_of_lt hn.2 hN2
  have hn0 : 0 < n := lt_of_lt_of_le hN1 hn.1
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have hq : (0 : ℚ) < n / 6 := by positivity
  have hun : 6 / (n : ℚ) ≤ I.u1 := by
    unfold Iv.u1
    apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hN1)
    exact_mod_cast hn.1
  have haU' : 533 * (6 / (n : ℚ)) ≤ c.aU := by linarith
  have haT' : 400 * (6 / (n : ℚ)) ≤ c.aT := by linarith
  refine ⟨fun s => ?_, fun s => ?_, fun y => ?_, fun y => ?_⟩
  · rw [eU]
    exact Qr_valid' hsh hq haU0 (by norm_num)
      (fun y => (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ)) (cnt_half_U hnP)
      (fun y hy => cnt_U_le' hnP hn0 haU' hy) s
  · rw [eT]
    exact Qr_valid' hsh hq haT0 (by norm_num)
      (fun y => (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ)) (cnt_half_T hnP)
      (fun y hy => cnt_T_le' hnP hn0 haT' hy) s
  · show _ ≤ _ * Box.Fm c.aU 2 y
    unfold Box.Fm
    split_ifs with hy
    · have : {x ∈ Icc 1 n | Uc x ∧ rho5 x < y} ⊆ {x ∈ Icc 1 n | Uc x ∧ rho5 x < 1 / 2} :=
        fun x hx => by
          rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 hy⟩
      have h1 : (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ) ≤
          #{x ∈ Icc 1 n | Uc x ∧ rho5 x < 1 / 2} := by exact_mod_cast card_le_card this
      rw [cnt_half_U hnP] at h1; rw [mul_zero]; exact h1
    · exact cnt_U_le' hnP hn0 haU' (lt_of_not_ge hy)
  · show _ ≤ _ * Box.Fm c.aT 1 y
    unfold Box.Fm
    split_ifs with hy
    · have : {x ∈ Icc 1 n | Tc x ∧ rho5 x < y} ⊆ {x ∈ Icc 1 n | Tc x ∧ rho5 x < 1 / 2} :=
        fun x hx => by
          rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 hy⟩
      have h1 : (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ) ≤
          #{x ∈ Icc 1 n | Tc x ∧ rho5 x < 1 / 2} := by exact_mod_cast card_le_card this
      rw [cnt_half_T hnP] at h1; rw [mul_zero]; exact h1
    · exact cnt_T_le' hnP hn0 haT' (lt_of_not_ge hy)

end Erdos883.AsymBoxG
