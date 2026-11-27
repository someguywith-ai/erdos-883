import Erdos883.MidSoundB4

/-!
# Mid-range box soundness (F6), part B6: the UU0 box option (model `t = 0`)

Model: framed bridge `[y] ++ IL(cells) ++ [ρ*]` on `[κ_lo - SH - j, κ_lo - SH]`, `m ≤ j q ≤ κ_lo q ≤ k`.
* `m + 1 ≤ k`: F5's `uu0Strat` (`core_F`).
* `m = k` (the tight case of V5 / M1 item (a)): a **new** strategy `uu1Strat` (`t = 1`, any `τ ∈ T_A`,
  bridges in the UU0 layout): real list = framed list minus its first pair (`dgood_mono`) plus two
  `E`-connectors through `τ`, each with `≥ q (1/2 - d_E) - e - 1` candidates; inserted by the Shift
  Lemma (`goodList_of_base`, `t₀ = 2`), using the tight rule `1/2 - d_E ≥ 1/5` and the side condition
  `q₁/5 - 2 ≥ e + 22`.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

/-- **The tight UU strategy** (`t = 1`, `j = m`): cycle `u' — τ — w 0 — ⋯ — w (m-2) = u* — u'`,
`w i = BW[ilIdx (m-2) i]` for `i < m - 2`, `BW = top (m-2) of U_A ∖ {u*, u'}`. -/
noncomputable def uu1Strat {A : Finset ℕ} {m : ℕ} (hne : (A.filter IsU).Nonempty) (u' τ : ℕ)
    (hm : 2 ≤ m) (hu'A : u' ∈ A) (hu'U : IsU u') (hu'ne : u' ≠ topEl (A.filter IsU) hne)
    (hdef : Nat.Coprime (topEl (A.filter IsU) hne) u') (hτA : τ ∈ A) (hτT : IsT τ)
    (hBW : m - 2 ≤ ((A.filter IsU) \ {topEl (A.filter IsU) hne, u'}).card) : UUStrategy A m where
  t := 1
  j := m
  u' := u'
  τ := fun _ => τ
  w := uu0W ((A.filter IsU) \ {topEl (A.filter IsU) hne, u'}) (topEl (A.filter IsU) hne) (m - 2)
  hj := hm
  hm := by omega
  hτA := fun _ _ => hτA
  hτT := fun _ _ => hτT
  hτ := fun i hi i' hi' _ => by omega
  hu'A := hu'A
  hu'U := hu'U
  hwA := fun i hi => by
    unfold uu0W
    split_ifs with h
    · exact (mem_filter.1 (mem_sdiff.1 (wget_mem hBW (ilIdx_lt h))).1).1
    · exact (mem_filter.1 (topEl_mem _ hne)).1
  hwU := fun i hi => by
    unfold uu0W
    split_ifs with h
    · exact (mem_filter.1 (mem_sdiff.1 (wget_mem hBW (ilIdx_lt h))).1).2
    · exact (mem_filter.1 (topEl_mem _ hne)).2
  hw := fun a ha b hb h => by
    unfold uu0W at h
    split_ifs at h with h1 h2 h2
    · exact ilIdx_inj h1 h2 (wget_inj hBW (ilIdx_lt h1) (ilIdx_lt h2) h)
    · have := wget_mem hBW (ilIdx_lt h1); rw [h] at this; simp at this
    · have := wget_mem hBW (ilIdx_lt h2); rw [← h] at this; simp at this
    · omega
  hu'w := fun i hi h => by
    unfold uu0W at h
    split_ifs at h with h1
    · have := wget_mem hBW (ilIdx_lt h1); rw [h] at this; simp at this
    · exact hu'ne h.symm
  hdef := by
    show Nat.Coprime (uu0W _ _ (m - 2) (m - 2)) u'
    unfold uu0W
    rw [if_neg (by omega)]
    exact hdef

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

/-- The built UU0 box model. -/
def boxB0 (mdl : Model) (u kl rh d j : ℚ) (M : ℕ) (p : ℚ) : Built :=
  ⟨(segItems 0 (j / M) (flb (phiX d rh 0) p
      (cellVal (fun s => mdl.QU (kl - 4 * u - j + s)) (j / M)) M (mdl.QU kl)) (M + 1)).map Prod.fst,
   (segItems 0 (j / M) (flb (phiX d rh 0) p
      (cellVal (fun s => mdl.QU (kl - 4 * u - j + s)) (j / M)) M (mdl.QU kl)) (M + 1)).map Prod.snd,
   j / M + 0 / M⟩

set_option maxHeartbeats 16000000 in
/-- **The UU0 box option.** -/
theorem box_UU0 (H : BCtx I mdl n A kl rh d) {M : ℕ} (hM : 2 ≤ M) {j : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j) (hjkl : j ≤ kl)
    {m : ℕ} (hm2 : 2 ≤ m) (hmq : (m : ℚ) ≤ j * (n / 6))
    (hTm : m + 1 - kA A ≤ (A.filter IsT).card)
    (htight : kl - 2 * I.u1 ≤ j → 1 / 5 ≤ 1 / 2 - min d 2)
    (hside : (I.e : ℚ) + 22 ≤ I.q1 / 5 - 2)
    {y : ℚ} (hy0 : 0 ≤ y) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl))
    (hslack : 0 ≤ slackPv K0 (boxB0 mdl I.u1 kl rh d j M y) I.u1 I.e) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have hu := H.hu0
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  have he1 : (0 : ℚ) ≤ I.e + 1 := by linarith
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hk40 := H.hk40
  have hk40n : 40 ≤ kA A := by exact_mod_cast hk40
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hk40n; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨u', hu'A, hu'U, hne', hcop, hyu⟩ :=
    partner_UU H.hC H.hW5 H.hN1' H.hV H.hn huA.1 hA hrs H.hkl hsur
  have hu'mem : u' ∈ A.filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := (A.filter IsU) \ {ustar, u'} with hBWdef
  have hBWc : BW.card = kA A - 2 := card_UA_erase2 hne hu'mem hne'
  have hmk : m ≤ kA A := by
    have : j * q ≤ kl * q := mul_le_mul_of_nonneg_right hjkl hq.le
    have h0 : kl * q ≤ (kA A : ℚ) := H.hkl
    have : (m : ℚ) ≤ kA A := by linarith
    exact_mod_cast this
  -- the model
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hj0 : 0 < j := by
    have : (0 : ℚ) < ((M : ℚ) + 2) * I.u1 := by positivity
    linarith
  have hwB : 1 ≤ j / M * q := H.hw hM hjM
  have hLBe : (M : ℚ) * (j / M) = j := by field_simp
  have hDle : j / M ≤ j / M + 0 / M := by simp
  unfold boxB0 at hslack
  by_cases hcase : m + 1 ≤ kA A
  · ------------------------------------------------------------------ UU0
    have hBW : m - 1 ≤ BW.card := by omega
    set S := uu0Strat (A := A) (m := m) hne u' (by omega) hu'A hu'U hne' hcop hBW with hS
    refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
    have hSt : S.t = 0 := rfl
    have hSu : S.u' = u' := rfl
    have hwS : S.w = uu0W BW ustar (m - 1) := rfl
    have hBW' : m - 1 ≤ BW.card := hBW
    set b := bUU 0 u' S.τ S.w with hb
    have hdem : ∀ dd, S.demands dd = demand A b 0 (block 0 S.τ) dd := by
      intro dd
      show demandUU A S.t S.u' S.τ S.w dd = _
      rw [hSt, hSu, hb]; rfl
    have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
    have hbi : ∀ i, 1 ≤ i → b i = S.w (i - 1) := by
      intro i hi; rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]; rfl
    have hwmem : ∀ i, i < m → S.w i ∈ A ∧ IsU (S.w i) := by
      intro i hi
      rw [hwS]; unfold uu0W
      split_ifs with h
      · have := wget_mem hBW' (ilIdx_lt h)
        exact mem_filter.1 (mem_sdiff.1 this).1
      · exact huA
    have hcls : ∀ i ≤ m, b i ∈ A ∧ IsU (b i) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0]; exact ⟨hu'A, hu'U⟩
      · rw [hbi i hpos]; exact hwmem _ (by omega)
    set Λ : ℕ → ℚ := fun dd => if dd < 0 then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
        else phiX d rh 0 (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
    have hℓ : ∀ dd < m, q * Λ dd - (I.e + 1) ≤ (S.demands dd).card := by
      intro dd hdd
      have h1 := hcls dd (by omega)
      have h2 := hcls (dd + 1) (by omega)
      rw [hdem]
      have hblk : (#(block 0 S.τ) : ℚ) ≤ 0 * q + 1 := by
        have : (#(block 0 S.τ) : ℚ) ≤ (0 : ℕ) := by exact_mod_cast card_block_le _ _
        push_cast at this; linarith
      exact demand_box H 0 b 0 (block 0 S.τ) hblk dd ⟨h1.1, h2.1⟩
        ⟨Or.inr h1.2, Or.inr h2.2⟩ (fun _ => ⟨h1.2, h2.2⟩)
    set zB := zwin BW (m - 1) with hzB
    have hpath : ∀ i ≤ m, rho5 (b i) = fpath (rho5 u') zB (m - 1) (rho5 ustar) i := by
      intro i hi
      unfold fpath
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_pos rfl]
      · rw [hbi i hpos, hwS, if_neg (by omega)]
        unfold uu0W
        by_cases him : i ≤ m - 1
        · rw [if_pos (by omega), if_pos him, hzB, zwin_eq_wget]
        · rw [if_neg (by omega), if_neg him]
    have hlist : (List.range m).map Λ = framedLBs (phiX d rh 0) (rho5 u') zB (m - 1) (rho5 ustar) := by
      have e1 : (List.range m).map Λ =
          (List.range m).map (fun i => phiX d rh 0 (rho5 (b i)) (rho5 (b (i + 1)))) := by
        apply List.map_congr_left
        intro i _
        simp only [hΛ]; simp
      rw [e1, map_pairs_fwd (phiX d rh 0) (fun i => rho5 (b i))
        (fpath (rho5 u') zB (m - 1) (rho5 ustar)) m hpath,
        framedLBs_eq_flb _ _ _ (by omega), show m - 1 + 1 = m by omega]
      rfl
    have hxB0 := H.bridge_H1 (lo := kl - 4 * I.u1 - j) (L := j) (by ring) (F := {ustar, u'})
      card_le_two (K := m - 1) hBW
    have hNB : ((m - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : ((m - 1 : ℕ) : ℚ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      linarith
    have key := core_F (phiX_mono d rh 0) (phiX_symm d rh 0) (monoShift H.hV.2.1 _) hq hwB hM hLBe
      (NB := m - 1) (by omega) hNB zB hxB0 hyu hrs hDle hqu he0 hslack
    refine goodList_of_base (t0 := 0) (by omega) he1 (by norm_num : (0 : ℚ) ≤ 20) hℓ ?_
      (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
    have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by simp
    rw [e2, hlist]
    rwa [show q * 0 + I.e + 21 = I.e + 1 + 20 by ring] at key
  · ------------------------------------------------------------------ tight: `m = k`
    have hmk' : m = kA A := by omega
    have hT1 : 1 ≤ (A.filter IsT).card := by omega
    obtain ⟨τ0, hτ0⟩ := card_pos.1 (show 0 < (A.filter IsT).card by omega)
    have hτA := (mem_filter.1 hτ0).1
    have hτT := (mem_filter.1 hτ0).2
    have hBW : m - 2 ≤ BW.card := by omega
    set S := uu1Strat (A := A) (m := m) hne u' τ0 hm2 hu'A hu'U hne' hcop hτA hτT hBW with hS
    refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
    have hSt : S.t = 1 := rfl
    have hSu : S.u' = u' := rfl
    have hwS : S.w = uu0W BW ustar (m - 2) := rfl
    have hτS : S.τ = fun _ => τ0 := rfl
    set b := bUU 1 u' S.τ S.w with hb
    have hdem : ∀ dd, S.demands dd = demand A b 2 (block 1 S.τ) dd := by
      intro dd
      show demandUU A S.t S.u' S.τ S.w dd = _
      rw [hSt, hSu, hb]; rfl
    have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
    have hb1 : b 1 = τ0 := by rw [hb]; unfold bUU; rw [if_neg (by omega), if_pos le_rfl]; rfl
    have hbi : ∀ i, 2 ≤ i → b i = S.w (i - 2) := by
      intro i hi; rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega),
        show i - 1 - 1 = i - 2 by omega]
    have hwmem : ∀ i, i < m - 1 → S.w i ∈ A ∧ IsU (S.w i) := fun i hi => ⟨S.hwA i hi, S.hwU i hi⟩
    have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (2 ≤ i → IsU (b i)) := by
      intro i hi
      rcases Nat.lt_or_ge i 2 with h | h
      · rcases Nat.lt_or_ge i 1 with h' | h'
        · have : i = 0 := by omega
          subst this; rw [hb0]; exact ⟨hu'A, Or.inr hu'U, fun h => absurd h (by omega)⟩
        · have : i = 1 := by omega
          subst this; rw [hb1]; exact ⟨hτA, Or.inl hτT, fun h => absurd h (by omega)⟩
      · rw [hbi i h]
        have := hwmem (i - 2) (by omega)
        exact ⟨this.1, Or.inr this.2, fun _ => this.2⟩
    set Λ : ℕ → ℚ := fun dd => if dd < 2 then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
        else phiX d rh 0 (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
    have hℓ : ∀ dd < m, q * Λ dd - (I.e + 1) ≤ (S.demands dd).card := by
      intro dd hdd
      have h1 := hcls dd (by omega)
      have h2 := hcls (dd + 1) (by omega)
      rw [hdem]
      have hblk : (#(block 1 S.τ) : ℚ) ≤ 0 * q + 1 := by
        have : (#(block 1 S.τ) : ℚ) ≤ (1 : ℕ) := by exact_mod_cast card_block_le _ _
        push_cast at this; linarith
      exact demand_box H 0 b 2 (block 1 S.τ) hblk dd ⟨h1.1, h2.1⟩ ⟨h1.2.1, h2.2.1⟩
        (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
    set zB := zwin BW (m - 2) with hzB
    have hpath : ∀ i, 1 ≤ i → i ≤ m - 1 → rho5 (b (i + 1)) =
        fpath (rho5 u') zB (m - 2) (rho5 ustar) i := by
      intro i hi1 hi
      unfold fpath
      rw [hbi (i + 1) (by omega), hwS, if_neg (by omega)]
      unfold uu0W
      by_cases him : i ≤ m - 2
      · rw [if_pos (by omega), if_pos him, hzB, zwin_eq_wget]
        congr 3
      · rw [if_neg (by omega), if_neg him]
    -- the base list: the framed list minus its first pair
    have hbase_eq : (List.range (m - 2)).map (fun i => Λ (2 + i)) =
        (List.range (m - 2)).map (fun i => flb (phiX d rh 0) (rho5 u') zB (m - 2) (rho5 ustar)
          (i + 1)) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [hΛ]
      rw [if_neg (by omega)]
      unfold flb
      rw [← hpath (i + 1) (by omega) (by omega), ← hpath (i + 1 + 1) (by omega) (by omega),
        show 2 + i = i + 1 + 1 by omega]
    have hfr : framedLBs (phiX d rh 0) (rho5 u') zB (m - 2) (rho5 ustar) =
        flb (phiX d rh 0) (rho5 u') zB (m - 2) (rho5 ustar) 0 ::
          (List.range (m - 2)).map (fun i => flb (phiX d rh 0) (rho5 u') zB (m - 2) (rho5 ustar)
            (i + 1)) := by
      rw [framedLBs_eq_flb _ _ _ (by omega), List.range_succ_eq_map]
      simp
    have hxB0 := H.bridge_H1 (lo := kl - 4 * I.u1 - j) (L := j) (by ring) (F := {ustar, u'})
      card_le_two (K := m - 2) hBW
    have hNB : ((m - 2 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : ((m - 2 : ℕ) : ℚ) ≤ m := by exact_mod_cast Nat.sub_le m 2
      linarith
    have key := core_F (phiX_mono d rh 0) (phiX_symm d rh 0) (monoShift H.hV.2.1 _) hq hwB hM hLBe
      (NB := m - 2) (by omega) hNB zB hxB0 hyu hrs hDle hqu he0 hslack
    rw [hfr, ← Multiset.cons_coe, Multiset.map_cons] at key
    have key' := dgood_mono key (Multiset.le_cons_self _ _)
    -- the two inserted connectors
    have hjkl' : kl - 2 * I.u1 ≤ j := by
      have : kA A ≤ j * q := by rw [← hmk']; exact_mod_cast hmq
      have h1 : (kA A : ℚ) ≤ j * q := this
      have h2 : kl * q ≤ j * q := le_trans H.hkl h1
      have : kl ≤ j := le_of_mul_le_mul_right h2 hq
      linarith
    have hdE := htight hjkl'
    have hI0 : (2 : ℚ) ≤ q * (1 / 2 - min d 2) - (I.e + 1) := by
      have h1 : I.q1 * (1 / 5) ≤ q * (1 / 2 - min d 2) :=
        mul_le_mul H.hqq1 hdE (by norm_num) hq.le
      linarith
    refine goodList_of_base (t0 := 2) (by omega) he1 (by norm_num : (0 : ℚ) ≤ 20) hℓ ?_ ?_
      (by norm_num) (I0 := q * (1 / 2 - min d 2) - (I.e + 1)) (by push_cast; linarith)
    · rw [hbase_eq]
      rwa [show q * 0 + I.e + 21 = I.e + 1 + 20 by ring] at key'
    · intro dd hdd
      have h1 := H.rho_half (hcls dd (by omega)).1
      have h2 := H.rho_half (hcls (dd + 1) (by omega)).1
      have hΛd : Λ dd = phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1))) := by
        simp only [hΛ]; rw [if_pos hdd]
      rw [hΛd, phiT_of_nonneg (rho5_nonneg _) (rho5_nonneg _)]
      have : (1 / 4 : ℚ) ≤ rho5 (b dd) * rho5 (b (dd + 1)) := by nlinarith
      have := mul_le_mul_of_nonneg_left this hq.le
      nlinarith

end Erdos883.MidSound
