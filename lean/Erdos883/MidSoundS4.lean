import Erdos883.MidSoundS3

/-!
# Mid-range soundness (F5), part S4: the TU strip strategy (`t ≥ 1`)

`strip_TU` : real `t ≥ 1`, `j = m + 1 - t ≤ k`, a TU partner certified by the model surplus, and a
nonnegative certified slack of the TU option (orientation `o`) ⇒ `Supplies A m`.
For `t ≥ 2` the real list is bridge (B) + block (F) (`core_BF`); for `t = 1` it is the bridge (B)
(`core_B`) plus the pad, inserted by the Shift Lemma (`ρ ≥ 1/2` below `P₇`).
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

/-- Canonical form of the TU / UU strip model. -/
theorem bw_TU_eq (mdl : Model) (u THR : ℚ) (Mb Mt : ℕ) (rs p : ℚ) (o : Bool) (bwin twin : ℚ × ℚ)
    (d : ℚ) (hb : bwin.1 < bwin.2) (ht : twin.1 < twin.2) (hMb : 2 ≤ Mb) (hMt : 2 ≤ Mt)
    (hQU : ∀ s, 0 ≤ mdl.QU s) (hQT : ∀ s, 0 ≤ mdl.QT s) (hrs : 0 ≤ rs) (hp : 0 ≤ p) :
    buildWindows ⟨mdl, u, Mb, THR⟩ ⟨mdl, u, Mt, THR⟩ rs p o bwin (some twin) d 0 false =
      ⟨(psBF (phiB d) (phiT d) (fun s => mdl.QU (bwin.1 + s)) (fun s => mdl.QT (twin.1 + s))
          ((bwin.2 - bwin.1) / Mb) ((twin.2 - twin.1) / Mt) Mb Mt rs p
          (cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb) (Mb - 1)) o).map Prod.fst,
        (psBF (phiB d) (phiT d) (fun s => mdl.QU (bwin.1 + s)) (fun s => mdl.QT (twin.1 + s))
          ((bwin.2 - bwin.1) / Mb) ((twin.2 - twin.1) / Mt) Mb Mt rs p
          (cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb) (Mb - 1)) o).map Prod.snd,
        2 * (bwin.2 - bwin.1) / Mb + (twin.2 - twin.1) / Mt⟩ := by
  rw [buildWindows_unfold_TU]
  obtain ⟨h1, h2⟩ := bseg_eq ⟨mdl, u, Mb, THR⟩ rs bwin d hb hMb hQU hrs
  rw [h2, tseg_eq ⟨mdl, u, Mt, THR⟩ p (cellVal (fun s => (⟨mdl, u, Mb, THR⟩ : Mid.Ctx).mdl.QU
    (bwin.1 + s)) ((bwin.2 - bwin.1) / (⟨mdl, u, Mb, THR⟩ : Mid.Ctx).M)
    ((⟨mdl, u, Mb, THR⟩ : Mid.Ctx).M - 1)) o twin d ht hMt hQT hp (hQU _), h1]
  rfl

lemma monoShift {Q : ℚ → ℚ} (hQ : Monotone Q) (c : ℚ) : Monotone (fun s => Q (c + s)) :=
  fun a b h => hQ (by linarith)

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The TU strip strategy.** -/
theorem strip_TU (H : SCtx I mdl n A kl kh rl rh d Mb Mt) {bwin twin : ℚ × ℚ}
    (hb1 : bwin.1 = kl - 4 * I.u1 - kh) (hb2 : bwin.2 = kl - 4 * I.u1)
    (ht1 : twin.1 = rl - rh - 4 * I.u1) (ht2 : twin.2 = 1 - rh - 4 * I.u1)
    {m t : ℕ} (htpos : 1 ≤ t) (htm : t ≤ m) (hjk : m + 1 - t ≤ kA A) (hj3 : 3 ≤ m + 1 - t)
    (htT : t ≤ (A.filter IsT).card)
    {x : ℚ} (hx0 : 0 ≤ x) (hsur : I.THR < mdl.QU kl - mdl.FT x - rh) (o : Bool)
    (hslack : 0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩
      (mdl.QU kl) x o bwin (some twin) d 0 false) I.u1 I.e)
    (hI0 : 1 + (I.e : ℚ) ≤ (n / 6) * (1 / 2 - d)) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  set j := m + 1 - t with hjdef
  have hk1 : 1 ≤ kA A := by omega
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hk1; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨τd, hτA, hτT, hcop, hxτ⟩ :=
    partner_TU H.hC H.hW5 H.hN1 H.hV H.hn huA.1 hA huA.2 hrs H.hrh hsur
  have hτTA : τd ∈ A.filter IsT := mem_filter.2 ⟨hτA, hτT⟩
  set BW := (A.filter IsU) \ {ustar} with hBWdef
  set TB := (A.filter IsT) \ {τd} with hTBdef
  have hBWc : BW.card = kA A - 1 := card_UA_erase hne
  have hTBc : TB.card = (A.filter IsT).card - 1 := by
    rw [hTBdef, card_sdiff_of_subset (singleton_subset_iff.2 hτTA), card_singleton]
  have hBW : j - 1 ≤ BW.card := by omega
  have hTB : t - 1 ≤ TB.card := by omega
  set S := tuStrat (A := A) (m := m) hne τd t j o htpos (by omega) (by omega) hτA hτT hcop hBW hTB with hS
  have hwS : S.w = tuW BW ustar j := rfl
  have hτS : S.τ = tuTau TB τd t o := rfl
  refine Or.inl ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
  set b := bTU t S.τ S.w with hb
  have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (t ≤ i → IsU (b i)) := by
    intro i hi
    rw [hb]; unfold bTU
    by_cases h : i < t
    · rw [if_pos h]
      exact ⟨S.hτA i h, Or.inl (S.hτT i h), fun h' => absurd h' (not_le.2 h)⟩
    · rw [if_neg h]
      exact ⟨S.hwA _ (by show i - t < j; omega), Or.inr (S.hwU _ (by show i - t < j; omega)),
        fun _ => S.hwU _ (by show i - t < j; omega)⟩
  set Λ : ℕ → ℚ := fun dd => if dd < t then phiT d (rho5 (b dd)) (rho5 (b (dd + 1)))
    else phiB d (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
  have hℓ : ∀ dd < m, (n / 6 : ℚ) * Λ dd - I.e ≤ (S.demands dd).card := by
    intro dd hdd
    have h1 := hcls dd (by omega)
    have h2 := hcls (dd + 1) (by omega)
    exact demand_phi H.hC H.hn hA H.hd2 hq H.hD H.hrh b t (block t S.τ) dd ⟨h1.1, h2.1⟩
      ⟨h1.2.1, h2.2.1⟩ (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
  -- the windows and the sockets
  set zB := zwin BW (j - 1) with hzB
  set zT := zwin TB (t - 1) with hzT
  have hbw : ∀ i, t ≤ i → b i = S.w (i - t) := fun i hi => by
    rw [hb]; unfold bTU; rw [if_neg (by omega)]
  have hbτ : ∀ i, i < t → b i = S.τ i := fun i hi => by
    rw [hb]; unfold bTU; rw [if_pos hi]
  have hw0 : rho5 (b t) = zB (j - 1 - 1) := by
    rw [hbw t le_rfl, Nat.sub_self, hwS, tu_w_zero (by omega), hzB, zwin_eq_wget]
    congr 2
  have hbB : ∀ i ≤ j - 1, rho5 (b (t + i)) =
      fpath (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1)) (j - 1 - i) := by
    intro i hi
    rw [hbw (t + i) (by omega), show t + i - t = i by omega, hwS]
    unfold fpath
    by_cases hi1 : i = j - 1
    · rw [if_pos (by omega), hi1, show j - 1 = j - 1 from rfl, tu_w_last (by omega)]
    · rw [if_neg (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by omega), tu_w_zero (by omega), hzB, zwin_eq_wget]
        congr 2
      · rw [if_pos (by omega), tu_w_mid (by omega) (by omega), hzB, zwin_eq_wget]
        congr 3
        omega
  have hTfwd : ∀ i ≤ t, o = false → rho5 (b i) =
      fpath (rho5 τd) zT (t - 1) (zB (j - 1 - 1)) i := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t
    · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_pos rfl]
      · rw [tu_τ_pos (by omega), if_neg hi0, if_pos (by omega), hzT, zwin_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ t, o = true → rho5 (b i) =
      fpath (zB (j - 1 - 1)) zT (t - 1) (rho5 τd) (t - i) := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t
    · subst hit; rw [hw0, Nat.sub_self, if_pos rfl]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_neg (by omega), if_neg (by omega)]
      · rw [tu_τ_pos (by omega), if_neg (by omega), if_pos (by omega), hzT, zwin_eq_wget, ho]
        unfold ori
        simp only [if_true]
        congr 3
        omega
  -- the bridge list
  have hBlist : ((List.range (j - 1)).map (fun i => Λ (t + i)) : Multiset ℚ) =
      ((framedLBs (phiB d) (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1)) : List ℚ) : Multiset ℚ) := by
    have e1 : (List.range (j - 1)).map (fun i => Λ (t + i)) =
        (List.range (j - 1)).map (fun i => phiB d (rho5 (b (t + i))) (rho5 (b (t + (i + 1))))) := by
      apply List.map_congr_left
      intro i hi
      simp only [hΛ]
      rw [if_neg (by omega)]
      rfl
    rw [e1, map_pairs_rev (phiB d) (phiB_symm d) (fun i => rho5 (b (t + i)))
      (fpath (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1))) (j - 1) hbB,
      framedLBs_eq_flb _ _ _ (by omega), show j - 1 - 1 + 1 = j - 1 by omega, Multiset.coe_reverse]
    rfl
  have hsplit : (List.range m).map Λ =
      (List.range t).map Λ ++ (List.range (j - 1)).map (fun i => Λ (t + i)) := by
    rw [← map_range_add]; congr 2; omega
  -- the model
  have hbwin : bwin.1 < bwin.2 := by rw [hb1, hb2]; linarith [H.hkh0]
  have htwin : twin.1 < twin.2 := by rw [ht1, ht2]; linarith [H.hrl1]
  have hQU := H.hV.1
  have hQT := H.hV.2.2.1
  have hrs0 : 0 ≤ mdl.QU kl := hQU kl
  have hmod := bw_TU_eq mdl I.u1 I.THR Mb Mt (mdl.QU kl) x o bwin twin d hbwin htwin H.hMb H.hMt
    hQU hQT hrs0 hx0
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
  have hxB := H.bridge_H1 hb1 hb2 (F := {ustar}) (by simp) (K := j - 1) hBW
  have hNB : ((j - 1 : ℕ) : ℚ) ≤ (bwin.2 - bwin.1) * (n / 6) := by
    rw [hLB]
    have h1 : ((j - 1 : ℕ) : ℚ) + 1 ≤ kA A := by exact_mod_cast (show j - 1 + 1 ≤ kA A by omega)
    have := H.hkh
    linarith
  have hbend : cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb) (Mb - 1) ≤
      zB (j - 1 - 1) := by
    refine le_trans ?_ (hxB (j - 1 - 1) (by omega))
    unfold cellVal
    apply H.hV.2.1
    have c1 : ((j - 1 - 1 : ℕ) : ℚ) = ((j - 1 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [c1]
    simp only [sub_self, zero_div, sub_zero]
    have c2 : ((Mb - 1 : ℕ) : ℚ) = (Mb : ℚ) - 1 := by
      rw [Nat.cast_sub (by have := H.hMb; omega)]; simp
    rw [c2]
    have hw0' : 0 ≤ (bwin.2 - bwin.1) / Mb := by rw [hLB]; exact div_nonneg H.hkh0.le hMbpos.le
    nlinarith
  rcases Nat.lt_or_ge t 2 with ht1' | ht2'
  · -- `t = 1`: bridge (B) + inserted pad
    have ht1e : t = 1 := by omega
    have key := core_B (φT := phiT d) (GT := fun s => mdl.QT (twin.1 + s)) (phiB_mono d) (phiB_symm d)
      (monoShift H.hV.2.1 bwin.1) hq hwB hwT H.hMb H.hMt hLBe
      (NB := j - 1) (by omega) hNB zB hxB hrs o hD hqu he0 hslack
    refine goodList_of_base (t0 := 1) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 22) hℓ ?_ ?_
      (by norm_num) (I0 := (n / 6 : ℚ) * (1 / 2 - d) - I.e) (by push_cast; linarith)
    · have e1 : (List.range (m - 1)).map (fun i => Λ (1 + i)) =
          (List.range (j - 1)).map (fun i => Λ (t + i)) := by
        rw [ht1e, show m - 1 = j - 1 by omega]
      rw [e1, hBlist]
      rwa [show (n / 6 : ℚ) * 0 + I.e + 22 = I.e + 22 by ring] at key
    · intro dd hdd
      have hdd0 : dd = 0 := by omega
      subst hdd0
      have hΛ0 : Λ 0 = phiT d (rho5 (b 0)) (rho5 (b 1)) := by
        simp only [hΛ]; rw [if_pos (by omega)]
      have hb0 : rho5 (b 0) = rho5 τd := by rw [hbτ 0 (by omega), hτS, tu_τ_zero]
      have hh1 : 1 / 2 ≤ rho5 (b 0) := by rw [hb0]; exact H.rho_half hτA
      have hh2 : 1 / 2 ≤ rho5 (b 1) := H.rho_half (hcls 1 (by omega)).1
      rw [hΛ0, phiT_of_nonneg (rho5_nonneg _) (rho5_nonneg _)]
      have : (1 / 4 : ℚ) ≤ rho5 (b 0) * rho5 (b 1) := by nlinarith
      have := mul_le_mul_of_nonneg_left this hq.le
      nlinarith
  · -- `t ≥ 2`: bridge (B) + block (F)
    have hxT := H.T_H1 ht1 ht2 (F := {τd}) (by simp) (K := t - 1) hTB
    have hNT : ((t - 1 : ℕ) : ℚ) ≤ (twin.2 - twin.1) * (n / 6) + 1 := by
      rw [hLT]
      have h1 := H.hTAle
      have h2 : ((t - 1 : ℕ) : ℚ) + 1 ≤ (A.filter IsT).card := by
        exact_mod_cast (show t - 1 + 1 ≤ (A.filter IsT).card by omega)
      linarith
    have key := core_BF (phiB_mono d) (phiB_symm d) (phiT_mono d) (phiT_symm d)
      (monoShift H.hV.2.1 bwin.1)
      (monoShift H.hV.2.2.2.1 twin.1)
      hq hwB hwT H.hMb H.hMt hLBe hLTe (NB := j - 1) (NT := t - 1) (by omega) hNB (by omega) hNT
      zB hxB zT hxT hrs hxτ hbend o hD hqu he0 hslack
    have hTlist : ((List.range t).map Λ : Multiset ℚ) =
        ((realT (phiT d) (rho5 τd) zT (t - 1) (zB (j - 1 - 1)) o : List ℚ) : Multiset ℚ) := by
      have e1 : (List.range t).map Λ =
          (List.range t).map (fun i => phiT d (rho5 (b i)) (rho5 (b (i + 1)))) := by
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_pos (List.mem_range.1 hi)]
      rw [e1]
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [map_pairs_fwd (phiT d) (fun i => rho5 (b i))
          (fpath (rho5 τd) zT (t - 1) (zB (j - 1 - 1))) t (fun i hi => hTfwd i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show t - 1 + 1 = t by omega]
        rfl
      · simp only [if_true]
        rw [map_pairs_rev (phiT d) (phiT_symm d) (fun i => rho5 (b i))
          (fpath (zB (j - 1 - 1)) zT (t - 1) (rho5 τd)) t (fun i hi => hTrev i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show t - 1 + 1 = t by omega, Multiset.coe_reverse]
        rfl
    refine goodList_of_base (t0 := 0) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 21) hℓ ?_
      (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
    have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by
      simp
    rw [e2, hsplit, ← Multiset.coe_add, hTlist, hBlist]
    rw [show (n / 6 : ℚ) * 0 + I.e + 21 = I.e + 21 by ring,
      add_comm ((framedLBs (phiB d) (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1)) : List ℚ) :
        Multiset ℚ)] at key
    exact key

end Erdos883.MidSound
