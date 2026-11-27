import Erdos883.MidSoundS5

/-!
# Mid-range soundness (F5), part S6: the UU strip strategy (`t ≥ 1`)

`strip_UU` : real `t ≥ 1`, `j = m + 1 - t ≤ k`, a UU partner `u'` certified by the model surplus,
F3's `Link.uuStrat`; real list = bridge (B) on `U_A ∖ {u*, u'}` + framed block
`[u'] ++ IL(top t of T_A) ++ [w₀]` (`core_BF`).
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The UU strip strategy** (`t ≥ 1`). -/
theorem strip_UU (H : SCtx I mdl n A kl kh rl rh d Mb Mt) {bwin twin : ℚ × ℚ}
    (hb1 : bwin.1 = kl - 4 * I.u1 - kh) (hb2 : bwin.2 = kl - 4 * I.u1)
    (ht1 : twin.1 = rl - rh - 4 * I.u1) (ht2 : twin.2 = 1 - rh - 4 * I.u1)
    {m t : ℕ} (htpos : 1 ≤ t) (htm : t ≤ m) (hjk : m + 1 - t ≤ kA A) (hj4 : 4 ≤ m + 1 - t)
    (htT : t ≤ (A.filter IsT).card)
    {y : ℚ} (hy0 : 0 ≤ y) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl)) (o : Bool)
    (hslack : 0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩
      (mdl.QU kl) y o bwin (some twin) d 0 false) I.u1 I.e) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  set j := m + 1 - t with hjdef
  set jj := j - 1 with hjjdef
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hjk; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨u', hu'A, hu'U, hne', hcop, hyu⟩ :=
    partner_UU H.hC H.hW5 H.hN1 H.hV H.hn huA.1 hA hrs H.hkl hsur
  have hu'mem : u' ∈ A.filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := (A.filter IsU) \ {ustar, u'} with hBWdef
  set TB := A.filter IsT with hTBdef
  have hBWc : BW.card = kA A - 2 := card_UA_erase2 hne hu'mem hne'
  have hBW : j - 2 ≤ BW.card := by omega
  set S := uuStrat (A := A) (m := m) hne u' t j o (by omega) (by omega) hu'A hu'U hne' hcop hBW htT
    with hS
  have hwS : S.w = tuW BW ustar jj := rfl
  have hτS : S.τ = uuTau TB t o := rfl
  refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
  set b := bUU t u' S.τ S.w with hb
  have huuE : uuE t = t + 1 := by unfold uuE; rw [if_neg (by omega)]
  have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
  have hbτ : ∀ i, 1 ≤ i → i ≤ t → b i = S.τ (i - 1) := fun i h1 h2 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_pos h2]
  have hbw : ∀ i, t + 1 ≤ i → b i = S.w (i - 1 - t) := fun i h1 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]
  have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (t + 1 ≤ i → IsU (b i)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hb0]; exact ⟨hu'A, Or.inr hu'U, fun _ => hu'U⟩
    by_cases hit : i ≤ t
    · rw [hbτ i hpos hit]
      exact ⟨S.hτA _ (by show i - 1 < t; omega), Or.inl (S.hτT _ (by show i - 1 < t; omega)),
        fun h => absurd h (by omega)⟩
    · rw [hbw i (by omega)]
      exact ⟨S.hwA _ (by show i - 1 - t < j - 1; omega),
        Or.inr (S.hwU _ (by show i - 1 - t < j - 1; omega)),
        fun _ => S.hwU _ (by show i - 1 - t < j - 1; omega)⟩
  set Λ : ℕ → ℚ := fun dd => if dd < t + 1 then phiT d (rho5 (b dd)) (rho5 (b (dd + 1)))
    else phiB d (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
  have hℓ : ∀ dd < m, (n / 6 : ℚ) * Λ dd - I.e ≤ (S.demands dd).card := by
    intro dd hdd
    have h1 := hcls dd (by omega)
    have h2 := hcls (dd + 1) (by omega)
    show _ ≤ ((demand A b (uuE t) (block t S.τ) dd).card : ℚ)
    rw [huuE]
    exact demand_phi H.hC H.hn hA H.hd2 hq H.hD H.hrh b (t + 1) (block t S.τ) dd ⟨h1.1, h2.1⟩
      ⟨h1.2.1, h2.2.1⟩ (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
  -- the windows and the sockets
  set zB := zwin BW (jj - 1) with hzB
  set zT := zwin TB t with hzT
  have hw0 : rho5 (b (t + 1)) = zB (jj - 1 - 1) := by
    rw [hbw (t + 1) le_rfl, show t + 1 - 1 - t = 0 by omega, hwS, tu_w_zero (by omega), hzB,
      zwin_eq_wget]
    congr 2
  have hbB : ∀ i ≤ jj - 1, rho5 (b (t + 1 + i)) =
      fpath (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) (jj - 1 - i) := by
    intro i hi
    rw [hbw (t + 1 + i) (by omega), show t + 1 + i - 1 - t = i by omega, hwS]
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
  have hTfwd : ∀ i ≤ t + 1, o = false → rho5 (b i) =
      fpath (rho5 u') zT t (zB (jj - 1 - 1)) i := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t + 1
    · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_pos rfl]
      · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
        unfold uuTau
        rw [zwin_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ t + 1, o = true → rho5 (b i) =
      fpath (zB (jj - 1 - 1)) zT t (rho5 u') (t + 1 - i) := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t + 1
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
  -- the bridge list
  have hBlist : ((List.range (jj - 1)).map (fun i => Λ (t + 1 + i)) : Multiset ℚ) =
      ((framedLBs (phiB d) (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) : List ℚ) :
        Multiset ℚ) := by
    have e1 : (List.range (jj - 1)).map (fun i => Λ (t + 1 + i)) =
        (List.range (jj - 1)).map
          (fun i => phiB d (rho5 (b (t + 1 + i))) (rho5 (b (t + 1 + (i + 1))))) := by
      apply List.map_congr_left
      intro i hi
      simp only [hΛ]
      rw [if_neg (by omega)]
      rfl
    rw [e1, map_pairs_rev (phiB d) (phiB_symm d) (fun i => rho5 (b (t + 1 + i)))
      (fpath (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1))) (jj - 1) hbB,
      framedLBs_eq_flb _ _ _ (by omega), show jj - 1 - 1 + 1 = jj - 1 by omega,
      Multiset.coe_reverse]
    rfl
  have hTlist : ((List.range (t + 1)).map Λ : Multiset ℚ) =
      ((realT (phiT d) (rho5 u') zT t (zB (jj - 1 - 1)) o : List ℚ) : Multiset ℚ) := by
    have e1 : (List.range (t + 1)).map Λ =
        (List.range (t + 1)).map (fun i => phiT d (rho5 (b i)) (rho5 (b (i + 1)))) := by
      apply List.map_congr_left
      intro i hi
      simp only [hΛ]
      rw [if_pos (List.mem_range.1 hi)]
    rw [e1]
    unfold realT
    cases o
    · simp only [Bool.false_eq_true, if_false]
      rw [map_pairs_fwd (phiT d) (fun i => rho5 (b i))
        (fpath (rho5 u') zT t (zB (jj - 1 - 1))) (t + 1) (fun i hi => hTfwd i hi rfl),
        framedLBs_eq_flb _ _ _ htpos]
      rfl
    · simp only [if_true]
      rw [map_pairs_rev (phiT d) (phiT_symm d) (fun i => rho5 (b i))
        (fpath (zB (jj - 1 - 1)) zT t (rho5 u')) (t + 1) (fun i hi => hTrev i hi rfl),
        framedLBs_eq_flb _ _ _ htpos, Multiset.coe_reverse]
      rfl
  have hsplit : (List.range m).map Λ =
      (List.range (t + 1)).map Λ ++ (List.range (jj - 1)).map (fun i => Λ (t + 1 + i)) := by
    rw [← map_range_add]; congr 2; omega
  -- the model
  have hbwin : bwin.1 < bwin.2 := by rw [hb1, hb2]; linarith [H.hkh0]
  have htwin : twin.1 < twin.2 := by rw [ht1, ht2]; linarith [H.hrl1]
  have hQU := H.hV.1
  have hQT := H.hV.2.2.1
  have hmod := bw_TU_eq mdl I.u1 I.THR Mb Mt (mdl.QU kl) y o bwin twin d hbwin htwin H.hMb H.hMt
    hQU hQT (hQU kl) hy0
  rw [hmod] at hslack
  have hLB : bwin.2 - bwin.1 = kh := by rw [hb1, hb2]; ring
  have hLT : twin.2 - twin.1 = 1 - rl := by rw [ht1, ht2]; ring
  have hMbpos : (0 : ℚ) < Mb := by exact_mod_cast (show 0 < Mb by have := H.hMb; omega)
  have hMtpos : (0 : ℚ) < Mt := by exact_mod_cast (show 0 < Mt by have := H.hMt; omega)
  have hwB : 1 ≤ (bwin.2 - bwin.1) / Mb * (n / 6) := by rw [hLB]; exact H.hw H.hMb H.hMbw
  have hwT : 1 ≤ (twin.2 - twin.1) / Mt * (n / 6) := by rw [hLT]; exact H.hw H.hMt H.hMtw
  have hLBe : (Mb : ℚ) * ((bwin.2 - bwin.1) / Mb) = bwin.2 - bwin.1 := by field_simp
  have hLTe : (Mt : ℚ) * ((twin.2 - twin.1) / Mt) = twin.2 - twin.1 := by field_simp
  have hD : 2 * ((bwin.2 - bwin.1) / Mb) + (twin.2 - twin.1) / Mt ≤
      2 * (bwin.2 - bwin.1) / Mb + (twin.2 - twin.1) / Mt := le_of_eq (by ring)
  have hxB := H.bridge_H1 hb1 hb2 (F := {ustar, u'}) card_le_two (K := jj - 1)
    (by rw [← hBWdef]; omega)
  rw [← hBWdef] at hxB
  have hNB : ((jj - 1 : ℕ) : ℚ) ≤ (bwin.2 - bwin.1) * (n / 6) := by
    rw [hLB]
    have h1 : ((jj - 1 : ℕ) : ℚ) + 1 ≤ kA A := by exact_mod_cast (show jj - 1 + 1 ≤ kA A by omega)
    have := H.hkh
    linarith
  have hbend : cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb) (Mb - 1) ≤
      zB (jj - 1 - 1) := by
    refine le_trans ?_ (hxB (jj - 1 - 1) (by omega))
    unfold cellVal
    apply H.hV.2.1
    have c1 : ((jj - 1 - 1 : ℕ) : ℚ) = ((jj - 1 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [c1]
    simp only [sub_self, zero_div, sub_zero]
    have c2 : ((Mb - 1 : ℕ) : ℚ) = (Mb : ℚ) - 1 := by
      rw [Nat.cast_sub (by have := H.hMb; omega)]; simp
    rw [c2]
    have hw0' : 0 ≤ (bwin.2 - bwin.1) / Mb := by rw [hLB]; exact div_nonneg H.hkh0.le hMbpos.le
    nlinarith
  have hxT0 := H.T_H1 ht1 ht2 (F := ∅) (by simp) (K := t) (by rw [sdiff_empty]; exact htT)
  rw [sdiff_empty] at hxT0
  have hNT : ((t : ℕ) : ℚ) ≤ (twin.2 - twin.1) * (n / 6) + 1 := by
    rw [hLT]
    have h1 := H.hTAle
    have h2 : (t : ℚ) ≤ (A.filter IsT).card := by exact_mod_cast htT
    linarith
  have key := core_BF (phiB_mono d) (phiB_symm d) (phiT_mono d) (phiT_symm d)
    (monoShift H.hV.2.1 bwin.1) (monoShift H.hV.2.2.2.1 twin.1)
    hq hwB hwT H.hMb H.hMt hLBe hLTe (NB := jj - 1) (NT := t) (by omega) hNB htpos hNT
    zB hxB zT hxT0 hrs hyu hbend o hD hqu he0 hslack
  refine goodList_of_base (t0 := 0) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 21) hℓ ?_
    (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
  have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by
    simp
  rw [e2, hsplit, ← Multiset.coe_add, hTlist, hBlist]
  rw [show (n / 6 : ℚ) * 0 + I.e + 21 = I.e + 21 by ring,
    add_comm ((framedLBs (phiB d) (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) : List ℚ) :
      Multiset ℚ)] at key
  exact key

end Erdos883.MidSound
