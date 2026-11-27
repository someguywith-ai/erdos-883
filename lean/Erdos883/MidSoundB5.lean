import Erdos883.MidSoundB4

/-!
# Mid-range box soundness (F6), part B5: the UU box option with model `t > 0`

Real split (`J = ⌊j q⌋`):
* `m ≤ t q + 1`: `(j, t)_real = (2, m - 1)`: the real list is the framed block `[u'] ++ IL ++ [u*]`
  (`core_TF`);
* otherwise `j_real = min(m, k, J + 3) ≥ 4`, `t_real = m + 1 - j_real ∈ [1, min(|T_A|, t q + 1)]`:
  bridge (B) on `U_A ∖ {u*, u'}` with `≤ j q + 1` elements + block (F) (`core_BF1`).
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

set_option maxHeartbeats 16000000 in
/-- **The UU box option** (model `t > 0`). -/
theorem box_UU (H : BCtx I mdl n A kl rh d) {M : ℕ} (hM12 : 12 ≤ M) {j t : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j) (htM : ((M : ℚ) + 2) * I.u1 ≤ t) (ht1 : t ≤ 1 - rh)
    (hjkl : j ≤ kl) (hj240 : 1 / 240 ≤ j)
    {m : ℕ} (hm2 : 2 ≤ m) (hmq : (m : ℚ) ≤ (j + t) * (n / 6))
    (hTm : m + 1 - kA A ≤ (A.filter IsT).card)
    {y : ℚ} (hy0 : 0 ≤ y) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl)) (o : Bool)
    (hslack : 0 ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M y o) I.u1 I.e) : Supplies A m := by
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
  have hk40n : 40 ≤ kA A := by exact_mod_cast hk40
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hk40n; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨u', hu'A, hu'U, hne', hcop, hyu⟩ :=
    partner_UU H.hC H.hW5 H.hN1' H.hV H.hn huA.1 hA hrs H.hkl hsur
  have hu'mem : u' ∈ A.filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := (A.filter IsU) \ {ustar, u'} with hBWdef
  set TB := A.filter IsT with hTBdef
  have hBWc : BW.card = kA A - 2 := card_UA_erase2 hne hu'mem hne'
  -- model facts
  have hM : 3 ≤ M := by omega
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM2 : 2 ≤ M := by omega
  have hj0 : 0 < j := by linarith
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
  by_cases hcase : (m : ℚ) ≤ t * q + 1
  · ------------------------------------------------------------------ `(j, t) = (2, m - 1)`
    set tr := m - 1 with htr
    have htrT : tr ≤ (A.filter IsT).card := by
      have h1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have : (tr : ℚ) < (A.filter IsT).card + 1 := by rw [htr, h1]; linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hBW : 2 - 2 ≤ BW.card := by omega
    set S := uuStrat (A := A) (m := m) hne u' tr 2 o le_rfl (by omega) hu'A hu'U hne' hcop hBW htrT
      with hS
    have hwS : S.w = tuW BW ustar (2 - 1) := rfl
    have hτS : S.τ = uuTau TB tr o := rfl
    refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
    set b := bUU tr u' S.τ S.w with hb
    have huuE : uuE tr = tr + 1 := by unfold uuE; rw [if_neg (by omega)]
    have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
    have hbτ : ∀ i, 1 ≤ i → i ≤ tr → b i = S.τ (i - 1) := fun i h1 h2 => by
      rw [hb]; unfold bUU; rw [if_neg (by omega), if_pos h2]
    have hbw : ∀ i, tr + 1 ≤ i → b i = S.w (i - 1 - tr) := fun i h1 => by
      rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]
    have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (tr + 1 ≤ i → IsU (b i)) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0]; exact ⟨hu'A, Or.inr hu'U, fun _ => hu'U⟩
      by_cases hit : i ≤ tr
      · rw [hbτ i hpos hit]
        exact ⟨S.hτA _ (by show i - 1 < tr; omega), Or.inl (S.hτT _ (by show i - 1 < tr; omega)),
          fun h => absurd h (by omega)⟩
      · rw [hbw i (by omega)]
        exact ⟨S.hwA _ (by show i - 1 - tr < 2 - 1; omega),
          Or.inr (S.hwU _ (by show i - 1 - tr < 2 - 1; omega)),
          fun _ => S.hwU _ (by show i - 1 - tr < 2 - 1; omega)⟩
    set Λ : ℕ → ℚ := fun dd => if dd < tr + 1 then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiX d rh t (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
    have hℓ : ∀ dd < m, q * Λ dd - (I.e + 1) ≤ (S.demands dd).card := by
      intro dd hdd
      have h1 := hcls dd (by omega)
      have h2 := hcls (dd + 1) (by omega)
      have hblk : (#(block tr S.τ) : ℚ) ≤ t * q + 1 := by
        have : (#(block tr S.τ) : ℚ) ≤ tr := by exact_mod_cast card_block_le _ _
        have h1 : ((m - 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.sub_le m 1
        rw [htr] at this
        linarith
      show _ ≤ ((demand A b (uuE tr) (block tr S.τ) dd).card : ℚ)
      rw [huuE]
      exact demand_box H t b (tr + 1) (block tr S.τ) hblk dd ⟨h1.1, h2.1⟩ ⟨h1.2.1, h2.2.1⟩
        (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
    set zT := zwin TB tr with hzT
    have hbe : b (tr + 1) = ustar := by
      rw [hbw (tr + 1) le_rfl, show tr + 1 - 1 - tr = 0 by omega, hwS, tu_w_last le_rfl]
    have hTfwd : ∀ i ≤ tr + 1, o = false → rho5 (b i) =
        fpath (rho5 u') zT tr (rho5 ustar) i := by
      intro i hi ho
      unfold fpath
      by_cases hit : i = tr + 1
      · subst hit; rw [hbe, if_neg (by omega), if_neg (by omega)]
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hb0, if_pos rfl]
        · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
          unfold uuTau
          rw [zwin_eq_wget, ho]
          unfold ori; simp
    have hTrev : ∀ i ≤ tr + 1, o = true → rho5 (b i) =
        fpath (rho5 ustar) zT tr (rho5 u') (tr + 1 - i) := by
      intro i hi ho
      unfold fpath
      by_cases hit : i = tr + 1
      · subst hit; rw [hbe, Nat.sub_self, if_pos rfl]
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hb0, if_neg (by omega), if_neg (by omega)]
        · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
          unfold uuTau
          rw [zwin_eq_wget, ho]
          unfold ori
          simp only [if_true]
          congr 3
          omega
    have htr1 : 1 ≤ tr := by omega
    have hTlist : ((List.range m).map Λ : Multiset ℚ) =
        ((realT (phiT (min d 2)) (rho5 u') zT tr (rho5 ustar) o : List ℚ) : Multiset ℚ) := by
      have e0 : m = tr + 1 := by omega
      have e1 : (List.range m).map Λ =
          (List.range (tr + 1)).map (fun i => phiT (min d 2) (rho5 (b i)) (rho5 (b (i + 1)))) := by
        rw [e0]
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_pos (List.mem_range.1 hi)]
      rw [e1]
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [map_pairs_fwd (phiT (min d 2)) (fun i => rho5 (b i))
          (fpath (rho5 u') zT tr (rho5 ustar)) (tr + 1) (fun i hi => hTfwd i hi rfl),
          framedLBs_eq_flb _ _ _ htr1]
        rfl
      · simp only [if_true]
        rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rho5 (b i))
          (fpath (rho5 ustar) zT tr (rho5 u')) (tr + 1) (fun i hi => hTrev i hi rfl),
          framedLBs_eq_flb _ _ _ htr1, Multiset.coe_reverse]
        rfl
    have hxT0 := H.T_H1 (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := ∅) (by simp)
      (K := tr) (by rw [sdiff_empty]; exact htrT)
    rw [sdiff_empty] at hxT0
    have hNT : ((tr : ℕ) : ℚ) ≤ t * q + 1 := by
      have h1 : ((m - 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.sub_le m 1
      rw [htr]; linarith
    have key := core_TF (φB := phiX d rh t) (φT := phiT (min d 2))
      (GB := fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (GT := fun s => mdl.QT (1 - rh - t - 4 * I.u1 + s))
      (wB := j / M) (wT := t / M) (Mb := M) (Mt := M) (LT := t) (phiT_mono _) (phiT_symm _) (monoShift H.hV.2.2.2.1 _) hq hwB hwT hM hM2 hLTe
      (NT := tr) htr1 hNT zT hxT0 (rs := mdl.QU kl) (a' := y) (e' := cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1)) hyu (le_trans hbend0 hrs) o hD hqu he0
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
    have hm16 : 16 ≤ m := by
      have : (15 : ℚ) < m := by linarith
      exact_mod_cast (show 15 < m by exact_mod_cast this)
    set jr : ℕ := min (min m (kA A)) (J + 3) with hjr
    set t' : ℕ := m + 1 - jr with htr
    set jj := jr - 1 with hjjdef
    have hjr4 : 4 ≤ jr := by omega
    have hjrk : jr ≤ kA A := by omega
    have htr1 : 1 ≤ t' := by omega
    have hjrm : t' + jr = m + 1 := by omega
    have hmk : (m : ℚ) ≤ kA A + t * q := by
      have : j * q ≤ kl * q := mul_le_mul_of_nonneg_right hjkl hq.le
      have h0 : kl * q ≤ (kA A : ℚ) := H.hkl
      nlinarith
    have hmJ : (m : ℚ) < J + 1 + t * q := by nlinarith
    have htrT : t' ≤ TB.card := by
      have c1 : m < J + 2 + (A.filter IsT).card := by
        have : (m : ℚ) < J + 2 + (A.filter IsT).card := by linarith
        exact_mod_cast this
      have c2 : 2 ≤ (A.filter IsT).card := by
        have : (2 : ℚ) < (A.filter IsT).card + 1 := by linarith
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have hTBe : TB.card = (A.filter IsT).card := rfl
      omega
    have htrq : (t' : ℚ) ≤ t * q + 1 := by
      have hcases : t' = 1 ∨ t' + kA A = m + 1 ∨ t' + J + 2 = m := by omega
      rcases hcases with h | h | h
      · rw [h]; push_cast; linarith
      · have : (t' : ℚ) + kA A = m + 1 := by exact_mod_cast h
        linarith
      · have : (t' : ℚ) + J + 2 = m := by exact_mod_cast h
        linarith
    have hNBq : ((jj - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : jj - 1 ≤ J + 1 := by omega
      have : ((jj - 1 : ℕ) : ℚ) ≤ J + 1 := by exact_mod_cast this
      linarith
    have hBW : jr - 2 ≤ BW.card := by omega
    set S := uuStrat (A := A) (m := m) hne u' t' jr o (by omega) hjrm hu'A hu'U hne' hcop hBW htrT
      with hS
    have hwS : S.w = tuW BW ustar jj := rfl
    have hτS : S.τ = uuTau TB t' o := rfl
    refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
    set b := bUU t' u' S.τ S.w with hb
    have huuE : uuE t' = t' + 1 := by unfold uuE; rw [if_neg (by omega)]
    have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
    have hbτ : ∀ i, 1 ≤ i → i ≤ t' → b i = S.τ (i - 1) := fun i h1 h2 => by
      rw [hb]; unfold bUU; rw [if_neg (by omega), if_pos h2]
    have hbw : ∀ i, t' + 1 ≤ i → b i = S.w (i - 1 - t') := fun i h1 => by
      rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]
    have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (t' + 1 ≤ i → IsU (b i)) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0]; exact ⟨hu'A, Or.inr hu'U, fun _ => hu'U⟩
      by_cases hit : i ≤ t'
      · rw [hbτ i hpos hit]
        exact ⟨S.hτA _ (by show i - 1 < t'; omega), Or.inl (S.hτT _ (by show i - 1 < t'; omega)),
          fun h => absurd h (by omega)⟩
      · rw [hbw i (by omega)]
        exact ⟨S.hwA _ (by show i - 1 - t' < jr - 1; omega),
          Or.inr (S.hwU _ (by show i - 1 - t' < jr - 1; omega)),
          fun _ => S.hwU _ (by show i - 1 - t' < jr - 1; omega)⟩
    set Λ : ℕ → ℚ := fun dd => if dd < t' + 1 then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiX d rh t (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
    have hℓ : ∀ dd < m, q * Λ dd - (I.e + 1) ≤ (S.demands dd).card := by
      intro dd hdd
      have h1 := hcls dd (by omega)
      have h2 := hcls (dd + 1) (by omega)
      have hblk : (#(block t' S.τ) : ℚ) ≤ t * q + 1 := by
        have : (#(block t' S.τ) : ℚ) ≤ t' := by exact_mod_cast card_block_le _ _
        linarith
      show _ ≤ ((demand A b (uuE t') (block t' S.τ) dd).card : ℚ)
      rw [huuE]
      exact demand_box H t b (t' + 1) (block t' S.τ) hblk dd ⟨h1.1, h2.1⟩ ⟨h1.2.1, h2.2.1⟩
        (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
    -- the windows and the sockets
    set zB := zwin BW (jj - 1) with hzB
    set zT := zwin TB t' with hzT
    have hw0 : rho5 (b (t' + 1)) = zB (jj - 1 - 1) := by
      rw [hbw (t' + 1) le_rfl, show t' + 1 - 1 - t' = 0 by omega, hwS, tu_w_zero (by omega), hzB,
        zwin_eq_wget]
      congr 2
    have hbB : ∀ i ≤ jj - 1, rho5 (b (t' + 1 + i)) =
        fpath (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) (jj - 1 - i) := by
      intro i hi
      rw [hbw (t' + 1 + i) (by omega), show t' + 1 + i - 1 - t' = i by omega, hwS]
      unfold fpath
      by_cases hi1 : i = jj - 1
      · rw [if_pos (by omega), hi1, tu_w_last (by omega)]
      · rw [if_neg (by omega)]
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_neg (by omega), tu_w_zero (by omega), hzB, zwin_eq_wget]
          congr 2
        · rw [if_pos (by omega), tu_w_mid (by omega) (by omega), hzB, zwin_eq_wget]
          congr 3
          omega
    have hTfwd : ∀ i ≤ t' + 1, o = false → rho5 (b i) =
        fpath (rho5 u') zT t' (zB (jj - 1 - 1)) i := by
      intro i hi ho
      unfold fpath
      by_cases hit : i = t' + 1
      · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hb0, if_pos rfl]
        · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
          unfold uuTau
          rw [zwin_eq_wget, ho]
          unfold ori; simp
    have hTrev : ∀ i ≤ t' + 1, o = true → rho5 (b i) =
        fpath (zB (jj - 1 - 1)) zT t' (rho5 u') (t' + 1 - i) := by
      intro i hi ho
      unfold fpath
      by_cases hit : i = t' + 1
      · subst hit; rw [hw0, Nat.sub_self, if_pos rfl]
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hb0, if_neg (by omega), if_neg (by omega)]
        · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
          unfold uuTau
          rw [zwin_eq_wget, ho]
          unfold ori
          simp only [if_true]
          congr 3
          omega
    have hBlist : ((List.range (jj - 1)).map (fun i => Λ (t' + 1 + i)) : Multiset ℚ) =
        ((framedLBs (phiX d rh t) (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) : List ℚ) :
          Multiset ℚ) := by
      have e1 : (List.range (jj - 1)).map (fun i => Λ (t' + 1 + i)) =
          (List.range (jj - 1)).map
            (fun i => phiX d rh t (rho5 (b (t' + 1 + i))) (rho5 (b (t' + 1 + (i + 1))))) := by
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_neg (by omega)]
        rfl
      rw [e1, map_pairs_rev (phiX d rh t) (phiX_symm d rh t) (fun i => rho5 (b (t' + 1 + i)))
        (fpath (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1))) (jj - 1) hbB,
        framedLBs_eq_flb _ _ _ (by omega), show jj - 1 - 1 + 1 = jj - 1 by omega,
        Multiset.coe_reverse]
      rfl
    have hTlist : ((List.range (t' + 1)).map Λ : Multiset ℚ) =
        ((realT (phiT (min d 2)) (rho5 u') zT t' (zB (jj - 1 - 1)) o : List ℚ) : Multiset ℚ) := by
      have e1 : (List.range (t' + 1)).map Λ =
          (List.range (t' + 1)).map (fun i => phiT (min d 2) (rho5 (b i)) (rho5 (b (i + 1)))) := by
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_pos (List.mem_range.1 hi)]
      rw [e1]
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [map_pairs_fwd (phiT (min d 2)) (fun i => rho5 (b i))
          (fpath (rho5 u') zT t' (zB (jj - 1 - 1))) (t' + 1) (fun i hi => hTfwd i hi rfl),
          framedLBs_eq_flb _ _ _ htr1]
        rfl
      · simp only [if_true]
        rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rho5 (b i))
          (fpath (zB (jj - 1 - 1)) zT t' (rho5 u')) (t' + 1) (fun i hi => hTrev i hi rfl),
          framedLBs_eq_flb _ _ _ htr1, Multiset.coe_reverse]
        rfl
    have hsplit : (List.range m).map Λ =
        (List.range (t' + 1)).map Λ ++ (List.range (jj - 1)).map (fun i => Λ (t' + 1 + i)) := by
      rw [← map_range_add]; congr 2; omega
    have hxB := H.bridge_H1 (lo := kl - 4 * I.u1 - j) (L := j) (by ring) (F := {ustar, u'})
      card_le_two (K := jj - 1) (by rw [← hBWdef]; omega)
    rw [← hBWdef] at hxB
    have hbend : cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1) ≤
        zB (jj - 1 - 1) := by
      refine le_trans ?_ (hxB (jj - 1 - 1) (by omega))
      unfold cellVal
      apply H.hV.2.1
      have c1 : ((jj - 1 - 1 : ℕ) : ℚ) = ((jj - 1 : ℕ) : ℚ) - 1 := by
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
    have hxT0 := H.T_H1 (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := ∅) (by simp)
      (K := t') (by rw [sdiff_empty]; exact htrT)
    rw [sdiff_empty] at hxT0
    have key := core_BF1 (phiX_mono d rh t) (phiX_symm d rh t) (phiT_mono _) (phiT_symm _)
      (monoShift H.hV.2.1 _) (monoShift H.hV.2.2.2.1 _)
      hq hwB hwT hM hM2 hLBe hLTe (NB := jj - 1) (NT := t') (by omega) hNBq htr1 htrq
      zB hxB zT hxT0 hrs hyu hbend o hD hqu he0 hslack
    refine goodList_of_base (t0 := 0) (by omega) he1 (by norm_num : (0 : ℚ) ≤ 20) hℓ ?_
      (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
    have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by
      simp
    rw [e2, hsplit, ← Multiset.coe_add, hTlist, hBlist]
    rw [show q * 0 + I.e + 21 = I.e + 1 + 20 by ring,
      add_comm ((framedLBs (phiX d rh t) (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) :
        List ℚ) : Multiset ℚ)] at key
    exact key

end Erdos883.MidSound
