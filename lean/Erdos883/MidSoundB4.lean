import Erdos883.MidSoundB3

/-!
# Mid-range box soundness (F6), part B4: the TU box option

Model: bridge window `[κ_lo - SH - j, κ_lo - SH]`, block window `[1 - ρ_hi - t - SH, 1 - ρ_hi - SH]`,
`M ≥ 3` cells each. Real split (`J = ⌊j q⌋`):
* `m ≤ t q`: `(j, t)_real = (1, m)`: the real list is the framed block `[τ_def] ++ IL ++ [u*]`
  (`core_TF`);
* otherwise `j_real = min(m - 1, k, J + 2) ≥ 3`, `t_real = m + 1 - j_real ∈ [2, min(|T_A|, t q + 1)]`:
  bridge (B) with `≤ j q + 1` window elements + block (F) (`core_BF1`); the `T`-link term costs
  `≤ 1` demand (`demand_box`).
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

/-- The two-segment box model list (TU / UU with `t > 0`). -/
def boxPS (mdl : Model) (u kl rh d j t : ℚ) (M : ℕ) (p : ℚ) (o : Bool) :
    List (Item × Option (ℕ × ℕ × ℕ)) :=
  psBF (phiX d rh t) (phiT (min d 2)) (fun s => mdl.QU (kl - 4 * u - j + s))
    (fun s => mdl.QT (1 - rh - t - 4 * u + s)) (j / M) (t / M) M M (mdl.QU kl) p
    (cellVal (fun s => mdl.QU (kl - 4 * u - j + s)) (j / M) (M - 1)) o

/-- The built box model (TU / UU with `t > 0`). -/
def boxB (mdl : Model) (u kl rh d j t : ℚ) (M : ℕ) (p : ℚ) (o : Bool) : Built :=
  ⟨(boxPS mdl u kl rh d j t M p o).map Prod.fst, (boxPS mdl u kl rh d j t M p o).map Prod.snd,
    2 * j / M + t / M⟩

set_option maxHeartbeats 16000000 in
/-- **The TU box option.** -/
theorem box_TU (H : BCtx I mdl n A kl rh d) {M : ℕ} (hM12 : 12 ≤ M) {j t : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j) (htM : ((M : ℚ) + 2) * I.u1 ≤ t) (ht1 : t ≤ 1 - rh)
    (hjkl : j ≤ kl) (hj240 : 1 / 240 ≤ j)
    {m : ℕ} (hm2 : 2 ≤ m) (hmq : (m : ℚ) ≤ (j + t) * (n / 6))
    (hTm : m + 1 - kA A ≤ (A.filter IsT).card)
    {x : ℚ} (hx0 : 0 ≤ x) (hsur : I.THR < mdl.QU kl - mdl.FT x - rh) (o : Bool)
    (hslack : 0 ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M x o) I.u1 I.e) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have hq8 := H.hq800
  have hu := H.hu0
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  have he1 : (0 : ℚ) ≤ I.e + 1 := by linarith
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hk40 := H.hk40
  have hk1 : 1 ≤ kA A := by exact_mod_cast (show (1 : ℚ) ≤ kA A by linarith)
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hk1; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨τd, hτA, hτT, hcop, hxτ⟩ :=
    partner_TU H.hC H.hW5 H.hN1' H.hV H.hn huA.1 hA huA.2 hrs H.hrh hsur
  have hτTA : τd ∈ A.filter IsT := mem_filter.2 ⟨hτA, hτT⟩
  set BW := (A.filter IsU) \ {ustar} with hBWdef
  set TB := (A.filter IsT) \ {τd} with hTBdef
  have hBWc : BW.card = kA A - 1 := card_UA_erase hne
  have hTBc : TB.card = (A.filter IsT).card - 1 := by
    rw [hTBdef, card_sdiff_of_subset (singleton_subset_iff.2 hτTA), card_singleton]
  -- model facts
  have hQU := H.hV.1
  have hQT := H.hV.2.2.1
  have hM : 3 ≤ M := by omega
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM2 : 2 ≤ M := by omega
  have hj0 : 0 < j := by linarith
  have ht0 : 0 < t := by
    have : (0 : ℚ) < ((M : ℚ) + 2) * I.u1 := by positivity
    linarith
  have hwB : 1 ≤ j / M * q := H.hw hM2 hjM
  have hwT : 1 ≤ t / M * q := H.hw hM2 htM
  have hLBe : (M : ℚ) * (j / M) = j := by field_simp
  have hLTe : (M : ℚ) * (t / M) = t := by field_simp
  have hD : 2 * (j / M) + t / M ≤ 2 * j / M + t / M := le_of_eq (by ring)
  have htq14 : (14 : ℚ) ≤ t * q := by
    have h1 : ((M : ℚ) + 2) * I.u1 * q ≤ t * q := mul_le_mul_of_nonneg_right htM hq.le
    have h2 : (14 : ℚ) ≤ M + 2 := by
      have : (12 : ℚ) ≤ M := by exact_mod_cast hM12
      linarith
    have h3 : (1 : ℚ) ≤ I.u1 * q := by rw [mul_comm]; exact hqu
    have h4 : (14 : ℚ) * 1 ≤ ((M : ℚ) + 2) * (I.u1 * q) := mul_le_mul h2 h3 (by norm_num) (by positivity)
    have h5 : ((M : ℚ) + 2) * I.u1 * q = ((M : ℚ) + 2) * (I.u1 * q) := by ring
    linarith
  have hTAq : t * q - 1 / 3 ≤ ((A.filter IsT).card : ℚ) := by
    have h0 : (1 - rh) * q - 1 / 3 ≤ ((A.filter IsT).card : ℚ) := H.hTA
    have : t * q ≤ (1 - rh) * q := mul_le_mul_of_nonneg_right ht1 hq.le
    linarith
  have hbend0 : cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1) ≤ mdl.QU kl := by
    unfold cellVal
    apply H.hV.2.1
    have c2 : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [c2]
    have : ((M : ℚ) - 1) * (j / M) ≤ j := by
      rw [show ((M : ℚ) - 1) * (j / M) = j - j / M by field_simp]
      have : 0 ≤ j / M := div_nonneg hj0.le hMpos.le
      linarith
    linarith
  unfold boxB boxPS at hslack
  by_cases hcase : (m : ℚ) ≤ t * q
  · ------------------------------------------------------------------ `(j, t) = (1, m)`
    have hmT : m ≤ (A.filter IsT).card := by
      have : (m : ℚ) < (A.filter IsT).card + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hBW : 1 - 1 ≤ BW.card := by omega
    have hTB : m - 1 ≤ TB.card := by omega
    set S := tuStrat (A := A) (m := m) hne τd m 1 o (by omega) le_rfl (by omega) hτA hτT hcop hBW
      hTB with hS
    have hwS : S.w = tuW BW ustar 1 := rfl
    have hτS : S.τ = tuTau TB τd m o := rfl
    refine Or.inl ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
    set b := bTU m S.τ S.w with hb
    have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (m ≤ i → IsU (b i)) := by
      intro i hi
      rw [hb]; unfold bTU
      by_cases h : i < m
      · rw [if_pos h]
        exact ⟨S.hτA i h, Or.inl (S.hτT i h), fun h' => absurd h' (not_le.2 h)⟩
      · rw [if_neg h]
        exact ⟨S.hwA _ (by show i - m < 1; omega), Or.inr (S.hwU _ (by show i - m < 1; omega)),
          fun _ => S.hwU _ (by show i - m < 1; omega)⟩
    set Λ : ℕ → ℚ := fun dd => if dd < m then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiX d rh t (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
    have hℓ : ∀ dd < m, q * Λ dd - (I.e + 1) ≤ (S.demands dd).card := by
      intro dd hdd
      have h1 := hcls dd (by omega)
      have h2 := hcls (dd + 1) (by omega)
      have hblk : (#(block m S.τ) : ℚ) ≤ t * q + 1 := by
        have : (#(block m S.τ) : ℚ) ≤ m := by exact_mod_cast card_block_le _ _
        linarith
      exact demand_box H t b m (block m S.τ) hblk dd ⟨h1.1, h2.1⟩ ⟨h1.2.1, h2.2.1⟩
        (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
    set zT := zwin TB (m - 1) with hzT
    have hbm : b m = ustar := by
      rw [hb]; unfold bTU; rw [if_neg (lt_irrefl m), Nat.sub_self, hwS, tu_w_last le_rfl]
    have hbτ : ∀ i, i < m → b i = S.τ i := fun i hi => by
      rw [hb]; unfold bTU; rw [if_pos hi]
    have hTfwd : ∀ i ≤ m, o = false → rho5 (b i) =
        fpath (rho5 τd) zT (m - 1) (rho5 ustar) i := by
      intro i hi ho
      unfold fpath
      by_cases him : i = m
      · subst him; rw [hbm, if_neg (by omega), if_neg (by omega)]
      · rw [hbτ i (by omega), hτS]
        by_cases hi0 : i = 0
        · subst hi0; rw [tu_τ_zero, if_pos rfl]
        · rw [tu_τ_pos (by omega), if_neg hi0, if_pos (by omega), hzT, zwin_eq_wget, ho]
          unfold ori; simp
    have hTrev : ∀ i ≤ m, o = true → rho5 (b i) =
        fpath (rho5 ustar) zT (m - 1) (rho5 τd) (m - i) := by
      intro i hi ho
      unfold fpath
      by_cases him : i = m
      · subst him; rw [hbm, Nat.sub_self, if_pos rfl]
      · rw [hbτ i (by omega), hτS]
        by_cases hi0 : i = 0
        · subst hi0; rw [tu_τ_zero, if_neg (by omega), if_neg (by omega)]
        · rw [tu_τ_pos (by omega), if_neg (by omega), if_pos (by omega), hzT, zwin_eq_wget, ho]
          unfold ori
          simp only [if_true]
          congr 3
          omega
    have hTlist : ((List.range m).map Λ : Multiset ℚ) =
        ((realT (phiT (min d 2)) (rho5 τd) zT (m - 1) (rho5 ustar) o : List ℚ) : Multiset ℚ) := by
      have e1 : (List.range m).map Λ =
          (List.range m).map (fun i => phiT (min d 2) (rho5 (b i)) (rho5 (b (i + 1)))) := by
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_pos (List.mem_range.1 hi)]
      rw [e1]
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [map_pairs_fwd (phiT (min d 2)) (fun i => rho5 (b i))
          (fpath (rho5 τd) zT (m - 1) (rho5 ustar)) m (fun i hi => hTfwd i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show m - 1 + 1 = m by omega]
        rfl
      · simp only [if_true]
        rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rho5 (b i))
          (fpath (rho5 ustar) zT (m - 1) (rho5 τd)) m (fun i hi => hTrev i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show m - 1 + 1 = m by omega, Multiset.coe_reverse]
        rfl
    have hxT := H.T_H1 (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := {τd}) (by simp)
      (K := m - 1) hTB
    have hNT : ((m - 1 : ℕ) : ℚ) ≤ t * q + 1 := by
      have : ((m - 1 : ℕ) : ℚ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      linarith
    have key := core_TF (φB := phiX d rh t) (φT := phiT (min d 2))
      (GB := fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (GT := fun s => mdl.QT (1 - rh - t - 4 * I.u1 + s))
      (wB := j / M) (wT := t / M) (Mb := M) (Mt := M) (LT := t) (phiT_mono _) (phiT_symm _) (monoShift H.hV.2.2.2.1 _) hq hwB hwT hM hM2 hLTe
      (NT := m - 1) (by omega) hNT zT hxT (rs := mdl.QU kl) (a' := x) (e' := cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1)) hxτ (le_trans hbend0 hrs) o hD hqu he0
      hslack
    refine goodList_of_base (t0 := 0) (by omega) he1 (by norm_num : (0 : ℚ) ≤ 20) hℓ ?_
      (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
    have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by simp
    rw [e2, hTlist]
    rwa [show q * 0 + I.e + 21 = I.e + 1 + 20 by ring] at key
  · ------------------------------------------------------------------ general split
    push Not at hcase
    obtain ⟨J, hJ1, hJ2⟩ := nat_floor_exists (j * q) (by positivity)
    have hJ3 : 3 ≤ J := by
      have : (3 : ℚ) < j * q := by nlinarith
      have : (3 : ℚ) < J + 1 := by linarith
      have : (2 : ℚ) < J := by linarith
      exact_mod_cast (show 2 < J by exact_mod_cast this)
    have hm15 : 15 ≤ m := by
      have : (14 : ℚ) < m := by linarith
      exact_mod_cast (show 14 < m by exact_mod_cast this)
    have hk40n : 40 ≤ kA A := by exact_mod_cast hk40
    set jr : ℕ := min (min (m - 1) (kA A)) (J + 2) with hjr
    set tr : ℕ := m + 1 - jr with htr
    have hjr3 : 3 ≤ jr := by omega
    have hjrk : jr ≤ kA A := by omega
    have htr2 : 2 ≤ tr := by omega
    have hjrm : tr + jr = m + 1 := by omega
    -- `t_real ≤ |T_A|` and `t_real ≤ t q + 1`
    have hmk : (m : ℚ) ≤ kA A + t * q := by
      have : j * q ≤ kl * q := mul_le_mul_of_nonneg_right hjkl hq.le
      have h0 : kl * q ≤ (kA A : ℚ) := H.hkl
      nlinarith
    have hmJ : (m : ℚ) < J + 1 + t * q := by nlinarith
    have htrT : tr ≤ (A.filter IsT).card := by
      have c1 : m < J + 2 + (A.filter IsT).card := by
        have : (m : ℚ) < J + 2 + (A.filter IsT).card := by linarith
        exact_mod_cast this
      have c2 : 2 ≤ (A.filter IsT).card := by
        have : (2 : ℚ) < (A.filter IsT).card + 1 := by linarith
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
      omega
    have htrq : (tr : ℚ) ≤ t * q + 1 := by
      have hcases : tr = 2 ∨ tr + kA A = m + 1 ∨ tr + J + 1 = m := by omega
      rcases hcases with h | h | h
      · rw [h]; push_cast; linarith
      · have : (tr : ℚ) + kA A = m + 1 := by exact_mod_cast h
        linarith
      · have : (tr : ℚ) + J + 1 = m := by exact_mod_cast h
        linarith
    have hNBq : ((jr - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : jr - 1 ≤ J + 1 := by omega
      have : ((jr - 1 : ℕ) : ℚ) ≤ J + 1 := by exact_mod_cast this
      linarith
    have hBW : jr - 1 ≤ BW.card := by omega
    have hTB : tr - 1 ≤ TB.card := by omega
    set S := tuStrat (A := A) (m := m) hne τd tr jr o (by omega) (by omega) hjrm hτA hτT hcop hBW
      hTB with hS
    have hwS : S.w = tuW BW ustar jr := rfl
    have hτS : S.τ = tuTau TB τd tr o := rfl
    refine Or.inl ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
    set b := bTU tr S.τ S.w with hb
    have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (tr ≤ i → IsU (b i)) := by
      intro i hi
      rw [hb]; unfold bTU
      by_cases h : i < tr
      · rw [if_pos h]
        exact ⟨S.hτA i h, Or.inl (S.hτT i h), fun h' => absurd h' (not_le.2 h)⟩
      · rw [if_neg h]
        exact ⟨S.hwA _ (by show i - tr < jr; omega), Or.inr (S.hwU _ (by show i - tr < jr; omega)),
          fun _ => S.hwU _ (by show i - tr < jr; omega)⟩
    set Λ : ℕ → ℚ := fun dd => if dd < tr then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiX d rh t (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
    have hℓ : ∀ dd < m, q * Λ dd - (I.e + 1) ≤ (S.demands dd).card := by
      intro dd hdd
      have h1 := hcls dd (by omega)
      have h2 := hcls (dd + 1) (by omega)
      have hblk : (#(block tr S.τ) : ℚ) ≤ t * q + 1 := by
        have : (#(block tr S.τ) : ℚ) ≤ tr := by exact_mod_cast card_block_le _ _
        linarith
      exact demand_box H t b tr (block tr S.τ) hblk dd ⟨h1.1, h2.1⟩ ⟨h1.2.1, h2.2.1⟩
        (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
    -- the windows and the sockets
    set zB := zwin BW (jr - 1) with hzB
    set zT := zwin TB (tr - 1) with hzT
    have hbw : ∀ i, tr ≤ i → b i = S.w (i - tr) := fun i hi => by
      rw [hb]; unfold bTU; rw [if_neg (by omega)]
    have hbτ : ∀ i, i < tr → b i = S.τ i := fun i hi => by
      rw [hb]; unfold bTU; rw [if_pos hi]
    have hw0 : rho5 (b tr) = zB (jr - 1 - 1) := by
      rw [hbw tr le_rfl, Nat.sub_self, hwS, tu_w_zero (by omega), hzB, zwin_eq_wget]
      congr 2
    have hbB : ∀ i ≤ jr - 1, rho5 (b (tr + i)) =
        fpath (rho5 ustar) zB (jr - 1 - 1) (zB (jr - 1 - 1)) (jr - 1 - i) := by
      intro i hi
      rw [hbw (tr + i) (by omega), show tr + i - tr = i by omega, hwS]
      unfold fpath
      by_cases hi1 : i = jr - 1
      · rw [if_pos (by omega), hi1, tu_w_last (by omega)]
      · rw [if_neg (by omega)]
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_neg (by omega), tu_w_zero (by omega), hzB, zwin_eq_wget]
          congr 2
        · rw [if_pos (by omega), tu_w_mid (by omega) (by omega), hzB, zwin_eq_wget]
          congr 3
          omega
    have hTfwd : ∀ i ≤ tr, o = false → rho5 (b i) =
        fpath (rho5 τd) zT (tr - 1) (zB (jr - 1 - 1)) i := by
      intro i hi ho
      unfold fpath
      by_cases hit : i = tr
      · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
      · rw [hbτ i (by omega), hτS]
        by_cases hi0 : i = 0
        · subst hi0; rw [tu_τ_zero, if_pos rfl]
        · rw [tu_τ_pos (by omega), if_neg hi0, if_pos (by omega), hzT, zwin_eq_wget, ho]
          unfold ori; simp
    have hTrev : ∀ i ≤ tr, o = true → rho5 (b i) =
        fpath (zB (jr - 1 - 1)) zT (tr - 1) (rho5 τd) (tr - i) := by
      intro i hi ho
      unfold fpath
      by_cases hit : i = tr
      · subst hit; rw [hw0, Nat.sub_self, if_pos rfl]
      · rw [hbτ i (by omega), hτS]
        by_cases hi0 : i = 0
        · subst hi0; rw [tu_τ_zero, if_neg (by omega), if_neg (by omega)]
        · rw [tu_τ_pos (by omega), if_neg (by omega), if_pos (by omega), hzT, zwin_eq_wget, ho]
          unfold ori
          simp only [if_true]
          congr 3
          omega
    have hBlist : ((List.range (jr - 1)).map (fun i => Λ (tr + i)) : Multiset ℚ) =
        ((framedLBs (phiX d rh t) (rho5 ustar) zB (jr - 1 - 1) (zB (jr - 1 - 1)) : List ℚ) :
          Multiset ℚ) := by
      have e1 : (List.range (jr - 1)).map (fun i => Λ (tr + i)) =
          (List.range (jr - 1)).map
            (fun i => phiX d rh t (rho5 (b (tr + i))) (rho5 (b (tr + (i + 1))))) := by
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_neg (by omega)]
        rfl
      rw [e1, map_pairs_rev (phiX d rh t) (phiX_symm d rh t) (fun i => rho5 (b (tr + i)))
        (fpath (rho5 ustar) zB (jr - 1 - 1) (zB (jr - 1 - 1))) (jr - 1) hbB,
        framedLBs_eq_flb _ _ _ (by omega), show jr - 1 - 1 + 1 = jr - 1 by omega,
        Multiset.coe_reverse]
      rfl
    have hsplit : (List.range m).map Λ =
        (List.range tr).map Λ ++ (List.range (jr - 1)).map (fun i => Λ (tr + i)) := by
      rw [← map_range_add]; congr 2; omega
    have hTlist : ((List.range tr).map Λ : Multiset ℚ) =
        ((realT (phiT (min d 2)) (rho5 τd) zT (tr - 1) (zB (jr - 1 - 1)) o : List ℚ) :
          Multiset ℚ) := by
      have e1 : (List.range tr).map Λ =
          (List.range tr).map (fun i => phiT (min d 2) (rho5 (b i)) (rho5 (b (i + 1)))) := by
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_pos (List.mem_range.1 hi)]
      rw [e1]
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [map_pairs_fwd (phiT (min d 2)) (fun i => rho5 (b i))
          (fpath (rho5 τd) zT (tr - 1) (zB (jr - 1 - 1))) tr (fun i hi => hTfwd i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show tr - 1 + 1 = tr by omega]
        rfl
      · simp only [if_true]
        rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rho5 (b i))
          (fpath (zB (jr - 1 - 1)) zT (tr - 1) (rho5 τd)) tr (fun i hi => hTrev i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show tr - 1 + 1 = tr by omega, Multiset.coe_reverse]
        rfl
    have hxB := H.bridge_H1 (lo := kl - 4 * I.u1 - j) (L := j) (by ring) (F := {ustar})
      (by simp) (K := jr - 1) hBW
    have hbend : cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1) ≤
        zB (jr - 1 - 1) := by
      refine le_trans ?_ (hxB (jr - 1 - 1) (by omega))
      unfold cellVal
      apply H.hV.2.1
      have c1 : ((jr - 1 - 1 : ℕ) : ℚ) = ((jr - 1 : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [c1]
      simp only [sub_self, zero_div, sub_zero]
      have c2 : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [c2]
      have : ((M : ℚ) - 1) * (j / M) ≤ j := by
        rw [show ((M : ℚ) - 1) * (j / M) = j - j / M by field_simp]
        have : 0 ≤ j / M := div_nonneg hj0.le hMpos.le
        linarith
      linarith
    have hxT := H.T_H1 (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := {τd}) (by simp)
      (K := tr - 1) hTB
    have hNT : ((tr - 1 : ℕ) : ℚ) ≤ t * q + 1 := by
      have : ((tr - 1 : ℕ) : ℚ) ≤ tr := by exact_mod_cast Nat.sub_le tr 1
      linarith
    have key := core_BF1 (phiX_mono d rh t) (phiX_symm d rh t) (phiT_mono _) (phiT_symm _)
      (monoShift H.hV.2.1 _) (monoShift H.hV.2.2.2.1 _)
      hq hwB hwT hM hM2 hLBe hLTe (NB := jr - 1) (NT := tr - 1) (by omega) hNBq (by omega) hNT
      zB hxB zT hxT hrs hxτ hbend o hD hqu he0 hslack
    refine goodList_of_base (t0 := 0) (by omega) he1 (by norm_num : (0 : ℚ) ≤ 20) hℓ ?_
      (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
    have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by
      simp
    rw [e2, hsplit, ← Multiset.coe_add, hTlist, hBlist]
    rw [show q * 0 + I.e + 21 = I.e + 1 + 20 by ring,
      add_comm ((framedLBs (phiX d rh t) (rho5 ustar) zB (jr - 1 - 1) (zB (jr - 1 - 1)) :
        List ℚ) : Multiset ℚ)] at key
    exact key

end Erdos883.MidSound
