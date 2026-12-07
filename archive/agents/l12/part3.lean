/-! ## Leaves -/

/-- One leaf box `[m0,m1] × [D0,D1] × [r0,r1]`, for all `n ∈ [nL, nH]`.
* `kind = 0`: family A (fixed `j = p`, `t = m+1-j`), model at `m1`;
* `kind = 1`: family B (fixed `t = p`, `j = m+1-t`), model at `m1`;
* `kind = 2`: family C (single `m = m0 = m1`, `j0 = p`, `w = r1 - r0`).
`sh = 0`: shape TU, otherwise UU/UU0. `G`: group size of the model (`CnPGroup.groupsOf`). -/
def leaf4 (nL nH N W W2 QU QT : ℕ) (m0 m1 D0 D1 r0 r1 kind sh p G : ℕ) : Bool :=
  let nE := max (max nL (6 * m0)) (6 * r0 - 3)
  let NTL := (nE + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 ((nH + 3) / 6)
  let Lt := lt1 nE W (qv QU (k0 - 1))
  let NCU := N - lu1 nE W (qv QU (k0 - 1))
  if kind = 0 then
    if sh = 0 then
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ 1 ≤ p ∧ (p + 1 ≤ m0 ∨ (m0 = m1 ∧ p ≤ m0)) ∧ p ≤ k0 ∧
        m1 + 1 - p + r1' ≤ NTL ∧ 1 + r1' ≤ Lt) &&
      (let gs := (groupsOf G m1 (m1 + 1 - p)).map fun g => (g.1, g.2,
          gvalTU nE W2 QU QT D1' (r1' + (m1 + 1 - p)) NTL r1' k0 p (m1 + 1 - p) (Lt - 1 - r1') g)
       contig gs 0 m1 && goodWm m1 gs)
    else
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ 2 ≤ p ∧ (p ≤ m0 ∨ (m0 = m1 ∧ p ≤ m0 + 1)) ∧ p ≤ k0 ∧
        m1 + 1 - p + r1' ≤ NTL ∧ 2 + NCU ≤ k0) &&
      (let gs := (groupsOf G m1 (m1 + 1 - p)).map fun g => (g.1, g.2,
          gvalUU nE W2 QU QT D1' (r1' + (m1 + 1 - p)) NTL r1' k0 p (m1 + 1 - p) (k0 - 2 - NCU) g)
       contig gs 0 m1 && goodWm m1 gs)
  else if kind = 1 then
    if sh = 0 then
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ 1 ≤ p ∧ p ≤ m0 ∧ m1 + 1 - p ≤ k0 ∧ p + r1' ≤ NTL ∧
        1 + r1' ≤ Lt) &&
      (let gs := (groupsOf G m1 p).map fun g => (g.1, g.2,
          gvalTU nE W2 QU QT D1' (r1' + p) NTL r1' k0 (m1 + 1 - p) p (Lt - 1 - r1') g)
       contig gs 0 m1 && goodWm m1 gs)
    else
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ p + 1 ≤ m0 ∧ m1 + 1 - p ≤ k0 ∧ p + r1' ≤ NTL ∧ 2 + NCU ≤ k0) &&
      (let gs := (groupsOf G m1 p).map fun g => (g.1, g.2,
          gvalUU nE W2 QU QT D1' (r1' + p) NTL r1' k0 (m1 + 1 - p) p (k0 - 2 - NCU) g)
       contig gs 0 m1 && goodWm m1 gs)
  else if kind = 2 then
    if sh = 0 then
      decide (1 ≤ m0 ∧ m0 = m1 ∧ 1 ≤ p ∧ p + (r1 - r0) + 1 ≤ m0 ∧ p ≤ k0 ∧
        m0 + 1 - p + r0 ≤ NTL ∧ 1 + r0 + (r1 - r0) ≤ Lt) &&
      (let gs := (groupsOf G (m0 - (r1 - r0)) (m0 + 1 - p - (r1 - r0))).map (fun g => (g.1, g.2,
          gvalTU nE W2 QU QT D1' (r0 + (m0 + 1 - p)) NTL (r0 + (r1 - r0)) k0 p
            (m0 + 1 - p - (r1 - r0)) (Lt - 1 - (r0 + (r1 - r0))) g)) ++
          (if r1 - r0 = 0 then [] else [(m0 - (r1 - r0), m0 - 1,
            lamC nE W2 QU QT D1' (r0 + (m0 + 1 - p))
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) - 1 - 1) / 2)
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) - 1 + 1) / 2)
              (false, k0 - p + (p - 1) / 2) (false, k0 - p + (p + 1) / 2))])
       contig gs 0 m0 && goodWm m0 gs)
    else
      decide (1 ≤ m0 ∧ m0 = m1 ∧ 2 ≤ p ∧ p + (r1 - r0) ≤ m0 ∧ p ≤ k0 ∧
        m0 + 1 - p + r0 ≤ NTL ∧ 2 + NCU ≤ k0) &&
      (let gs := (groupsOf G (m0 - (r1 - r0)) (m0 + 1 - p - (r1 - r0))).map (fun g => (g.1, g.2,
          gvalUU nE W2 QU QT D1' (r0 + (m0 + 1 - p)) NTL (r0 + (r1 - r0)) (kBC k0 p (r1 - r0)) p
            (m0 + 1 - p - (r1 - r0)) (k0 - 2 - NCU) g)) ++
          (if r1 - r0 = 0 then [] else [(m0 - (r1 - r0), m0 - 1,
            lamC nE W2 QU QT D1' (r0 + (m0 + 1 - p))
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) - 1) / 2)
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) + 1) / 2)
              (false, k0 - p + (p - 2) / 2) (false, k0 - p + p / 2))])
       contig gs 0 m0 && goodWm m0 gs)
  else false

theorem leaf4_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) (hnL : nL ≤ n)
    {m0 m1 D0 D1 r0 r1 kind sh p G m : ℕ} (hm0 : m0 ≤ m) (hm1 : m ≤ m1) (hm6 : 6 * m ≤ n)
    (hD : D0 ≤ Dd n A ∧ Dd n A ≤ D1) (hr : r0 ≤ Rr n A ∧ Rr n A ≤ r1)
    (h : leaf4 nL nH uL.length W W2 QU QT m0 m1 D0 D1 r0 r1 kind sh p G = true) :
    Supplies A m := by
  obtain ⟨f1, f2, f3, f4⟩ := c.facts
  have hnE : max (max nL (6 * m0)) (6 * r0 - 3) ≤ n := by omega
  have hNTL : (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6 ≤ (n + 3) / 6 :=
    Nat.div_le_div_right hnE
  have hD' : Dd n A ≤ min D1 (uL.length - 1 - r0) := by omega
  unfold leaf4 at h
  simp only at h
  split_ifs at h with hk0 hs0 hk1 hs1 hk2 hs2
  · -- family A, TU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    refine tu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := p) (t := m + 1 - p) le_rfl (by omega) (by omega) a3 (by omega) (by omega) (by omega)
      (by omega) a7 hD' (le_refl _) _ hcg hgw hm1 (tauB (m + 1 - p - 1) (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famA_TU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := p) (t := m + 1 - p)
      (t1 := m1 + 1 - p) (X := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))
        - 1 - min r1 ((nH + 3) / 6)) (X' := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W
        (qv QU (D0 + r0 + 1 - 1)) - 1 - min r1 ((nH + 3) / 6)) (d := d)
      hNTL le_rfl (by omega) (by omega) (by omega) (by omega)
    exact bnd_gvalTU h1 h2 F.1 F.2.1 F.2.2
  · -- family A, UU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    refine uu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := p) (t := m + 1 - p) le_rfl (by omega) (by omega) a3 (by omega) a5
      (by omega) a7 hD' (by omega : min r1 ((nH + 3) / 6) + (m + 1 - p) ≤
        min r1 ((nH + 3) / 6) + (m1 + 1 - p)) _ hcg hgw hm1
      (tauB (m + 1 - p) (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famA_UU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := p) (t := m + 1 - p)
      (t1 := m1 + 1 - p) (Y := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))))
      (Y' := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1)))) (d := d)
      hNTL le_rfl (by omega) (by omega) (by omega) (by omega)
    exact bnd_gvalUU h1 h2 F.1 F.2.1 F.2.2
  · -- family B, TU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    refine tu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := m + 1 - p) (t := p) le_rfl (by omega) (by omega) (by omega) a3 (by omega) (by omega)
      (by omega) a7 hD' (le_refl _) _ hcg hgw hm1 (tauB p (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famB_TU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := m + 1 - p) (j1 := m1 + 1 - p)
      (t := p) (X := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))
        - 1 - min r1 ((nH + 3) / 6)) (X' := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W
        (qv QU (D0 + r0 + 1 - 1)) - 1 - min r1 ((nH + 3) / 6)) (d := d)
      hNTL le_rfl a3 (by omega) (by omega) a5 (by omega)
    exact bnd_gvalTU h1 h2 F.1 F.2.1 F.2.2
  · -- family B, UU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, hcg, hgw⟩ := h
    refine uu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := m + 1 - p) (t := p) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) a6 hD' (le_refl _) _ hcg hgw hm1 (tauB (p + 1) (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famB_UU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := m + 1 - p) (j1 := m1 + 1 - p)
      (t := p) (Y := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))))
      (Y' := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1)))) (d := d)
      hNTL le_rfl (by omega) (by omega) a4 (by omega)
    exact bnd_gvalUU h1 h2 F.1 F.2.1 F.2.2
  · -- family C, TU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    subst a2
    have hmm : m = m0 := by omega
    subst hmm
    refine tu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1 + (Rr n A - r0))
      (R := r0 + (Rr n A - r0)) (j := p + (Rr n A - r0)) (t := m + 1 - p - (Rr n A - r0))
      (pen := r0 + (m + 1 - p)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hD' (by omega) _ hcg hgw le_rfl
      (tauCT (m + 1 - p) p (r1 - r0) (Rr n A - r0))
      (fun d hd => by have := tauCT_lt (t0 := m + 1 - p) (j0 := p) (w := r1 - r0)
                        (δ := Rr n A - r0) (d := d) (by omega) (by omega) a3 (by omega); omega)
      (fun d hd d' hd' h => tauCT_inj (by omega) (by omega) a3 (by omega) (by omega) h) ?_
    intro d hd g hg h1 h2
    have F := famC_TU (NT := (max (max nL (6 * m)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r0 := r0) (k0 := D0 + r0 + 1) (j0 := p) (t0 := m + 1 - p) (w := r1 - r0)
      (δ := Rr n A - r0) (X := lt1 (max (max nL (6 * m)) (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))
        - 1 - (r0 + (r1 - r0))) (X' := lt1 (max (max nL (6 * m)) (6 * r0 - 3)) W
        (qv QU (D0 + r0 + 1 - 1)) - 1 - (r0 + (Rr n A - r0))) (d := d)
      hNTL (by omega) (by omega) (by omega) a3 a5 (by omega) (by omega)
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
      simp only at h1 h2 ⊢
      by_cases he : tauCT (m + 1 - p) p (r1 - r0) (Rr n A - r0) d < m + 1 - p - (r1 - r0) + p - 1
      · have F1 := F.1 he
        exact bnd_gvalTU h1 h2 F1.1 F1.2.1 F1.2.2
      · rw [gvalTU_zero (by omega)]; left; rfl
    · split at hg
      · simp at hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp only at h1 h2 ⊢
        exact bnd_lamC (F.2 (by omega))
  · -- family C, UU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    subst a2
    have hmm : m = m0 := by omega
    subst hmm
    refine uu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1 + (Rr n A - r0))
      (R := r0 + (Rr n A - r0)) (j := p + (Rr n A - r0)) (t := m + 1 - p - (Rr n A - r0))
      (pen := r0 + (m + 1 - p)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) a7 hD' (by omega) _ hcg hgw le_rfl
      (tauCU (m + 1 - p) p (r1 - r0) (Rr n A - r0))
      (fun d hd => by have := tauCU_lt (t0 := m + 1 - p) (j0 := p) (w := r1 - r0)
                        (δ := Rr n A - r0) (d := d) (by omega) (by omega) a3 (by omega); omega)
      (fun d hd d' hd' h => tauCU_inj (by omega) (by omega) a3 (by omega) (by omega) h) ?_
    intro d hd g hg h1 h2
    have F := famC_UU (NT := (max (max nL (6 * m)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r0 := r0) (k0 := D0 + r0 + 1) (j0 := p) (t0 := m + 1 - p) (w := r1 - r0)
      (δ := Rr n A - r0) (Y := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))))
      (Y' := D0 + r0 + 1 + (Rr n A - r0) - 2 - (uL.length - lu1 (max (max nL (6 * m))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1)))) (d := d)
      hNTL (by omega) (by omega) (by omega) a3 a5 (by omega) (by omega)
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
      simp only at h1 h2 ⊢
      by_cases he : tauCU (m + 1 - p) p (r1 - r0) (Rr n A - r0) d < m + 1 - p - (r1 - r0) + p - 1
      · have F1 := F.1 he
        exact bnd_gvalUU h1 h2 F1.1 F1.2.1 F1.2.2
      · rw [gvalUU_zero (by omega) (by omega)]; left; rfl
    · split at hg
      · simp at hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp only at h1 h2 ⊢
        exact bnd_lamC (F.2 (by omega))
  · simp at h

--PART4
