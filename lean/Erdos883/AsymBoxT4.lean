import Erdos883.AsymBoxT3

/-!
# BoxSound tail (G4), part T4: the TU cores on the kept set

F6's TU box arguments (`MidSoundB4`, via G3's `AsymBoxC4`) with the capped values `ρ̃`, the
strategy built in the kept set `A' = Ak n A` (windows anchored at the original positions), and the
conclusion stated as goodness of the capped core list (no real demands here):
* `coreTU_BF` : any split `(t_r, j_r)`, `t_r ≥ 2`, `j_r ≥ 3`, `t_r ≤ t q + 1`, `j_r - 1 ≤ j q + 1`
  (shape B + F, `core_BF1`);
* `coreTU_TF` : `(t_r, j_r) = (m_c, 1)` (shape F alone, `core_TF`).
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

variable {I : Iv} {THR : ℚ} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

set_option maxHeartbeats 16000000 in
/-- **TU core, shape B + F.** -/
theorem coreTU_BF (H : BCtxZ I THR mdl n A kl rh d) {M : ℕ} (hM12 : 12 ≤ M) {j t : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j) (htM : ((M : ℚ) + 2) * I.u1 ≤ t)
    {x : ℚ} (hx : 1 / 2 ≤ x) (hsur : THR < mdl.QU kl - mdl.FT x - rh) (o : Bool) {nd : ℚ}
    (hslack : nd ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M x o) I.u1 0)
    {mc tr jr : ℕ} (hm : tr + jr = mc + 1) (htr2 : 2 ≤ tr) (hjr3 : 3 ≤ jr)
    (hjrk : jr ≤ kA (Ak n A)) (htrT : tr ≤ ((Ak n A).filter IsT).card)
    (htrq : (tr : ℚ) ≤ t * (n / 6) + 1) (hjrq : ((jr - 1 : ℕ) : ℚ) ≤ j * (n / 6) + 1) :
    ∃ S : TUStrategy (Ak n A) mc, S.t = tr ∧ S.j = jr ∧
      DGood ((n : ℚ) / 6 * nd + 21)
        ((((List.range mc).map (LamZ d rh t (bTU S.t S.τ S.w) S.t) : List ℚ) : Multiset ℚ).map
          (((n : ℚ) / 6) * ·)) := by
  classical
  have hq := H.hq
  have hqu := H.hqu
  have hu := H.hu0
  set q : ℚ := (n : ℚ) / 6 with hqdef
  obtain ⟨hne, hrs, τd, hτA, hτT, hcop, hxτ⟩ := setupTU H hx hsur
  set ustar := topEl ((Ak n A).filter IsU) hne with hustar
  have hτTA : τd ∈ (Ak n A).filter IsT := mem_filter.2 ⟨hτA, hτT⟩
  set BW := ((Ak n A).filter IsU) \ {ustar} with hBWdef
  set TB := ((Ak n A).filter IsT) \ {τd} with hTBdef
  have hBWc : BW.card = kA (Ak n A) - 1 := card_UA_erase hne
  have hTBc : TB.card = ((Ak n A).filter IsT).card - 1 := by
    rw [hTBdef, card_sdiff_of_subset (singleton_subset_iff.2 hτTA), card_singleton]
  have hM : 3 ≤ M := by omega
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM2 : 2 ≤ M := by omega
  have hj0 : 0 < j := by
    have : (0 : ℚ) < ((M : ℚ) + 2) * I.u1 := by positivity
    linarith
  have hwB : 1 ≤ j / M * q := H.hw hM2 hjM
  have hwT : 1 ≤ t / M * q := H.hw hM2 htM
  have hLBe : (M : ℚ) * (j / M) = j := by field_simp
  have hLTe : (M : ℚ) * (t / M) = t := by field_simp
  have hD : 2 * (j / M) + t / M ≤ 2 * j / M + t / M := le_of_eq (by ring)
  unfold boxB boxPS at hslack
  have hBW : jr - 1 ≤ BW.card := by omega
  have hTB : tr - 1 ≤ TB.card := by omega
  set S := tuStrat (A := Ak n A) (m := mc) hne τd tr jr o (by omega) (by omega) hm hτA hτT hcop
    hBW hTB with hS
  have hwS : S.w = tuW BW ustar jr := rfl
  have hτS : S.τ = tuTau TB τd tr o := rfl
  refine ⟨S, rfl, rfl, ?_⟩
  show DGood (q * nd + 21)
    ((((List.range mc).map (LamZ d rh t (bTU tr S.τ S.w) tr) : List ℚ) : Multiset ℚ).map (q * ·))
  set b := bTU tr S.τ S.w with hb
  set zB := zwinT BW (jr - 1) with hzB
  set zT := zwinT TB (tr - 1) with hzT
  have hbw : ∀ i, tr ≤ i → b i = S.w (i - tr) := fun i hi => by
    rw [hb]; unfold bTU; rw [if_neg (by omega)]
  have hbτ : ∀ i, i < tr → b i = S.τ i := fun i hi => by
    rw [hb]; unfold bTU; rw [if_pos hi]
  have hw0 : rhoT (b tr) = zB (jr - 1 - 1) := by
    rw [hbw tr le_rfl, Nat.sub_self, hwS, tu_w_zero (by omega), hzB, zwinT_eq_wget]
    congr 2
  have hbB : ∀ i ≤ jr - 1, rhoT (b (tr + i)) =
      fpath (rhoT ustar) zB (jr - 1 - 1) (zB (jr - 1 - 1)) (jr - 1 - i) := by
    intro i hi
    rw [hbw (tr + i) (by omega), show tr + i - tr = i by omega, hwS]
    unfold fpath
    by_cases hi1 : i = jr - 1
    · rw [if_pos (by omega), hi1, tu_w_last (by omega)]
    · rw [if_neg (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by omega), tu_w_zero (by omega), hzB, zwinT_eq_wget]
        congr 2
      · rw [if_pos (by omega), tu_w_mid (by omega) (by omega), hzB, zwinT_eq_wget]
        congr 3
        omega
  have hTfwd : ∀ i ≤ tr, o = false → rhoT (b i) =
      fpath (rhoT τd) zT (tr - 1) (zB (jr - 1 - 1)) i := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = tr
    · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_pos rfl]
      · rw [tu_τ_pos (by omega), if_neg hi0, if_pos (by omega), hzT, zwinT_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ tr, o = true → rhoT (b i) =
      fpath (zB (jr - 1 - 1)) zT (tr - 1) (rhoT τd) (tr - i) := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = tr
    · subst hit; rw [hw0, Nat.sub_self, if_pos rfl]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_neg (by omega), if_neg (by omega)]
      · rw [tu_τ_pos (by omega), if_neg (by omega), if_pos (by omega), hzT, zwinT_eq_wget, ho]
        unfold ori
        simp only [if_true]
        congr 3
        omega
  have hBlist : ((List.range (jr - 1)).map (fun i => LamZ d rh t b tr (tr + i)) : Multiset ℚ) =
      ((framedLBs (phiX d rh t) (rhoT ustar) zB (jr - 1 - 1) (zB (jr - 1 - 1)) : List ℚ) :
        Multiset ℚ) := by
    have e1 : (List.range (jr - 1)).map (fun i => LamZ d rh t b tr (tr + i)) =
        (List.range (jr - 1)).map
          (fun i => phiX d rh t (rhoT (b (tr + i))) (rhoT (b (tr + (i + 1))))) := by
      apply List.map_congr_left
      intro i hi
      unfold LamZ
      rw [if_neg (by omega)]
      rfl
    rw [e1, map_pairs_rev (phiX d rh t) (phiX_symm d rh t) (fun i => rhoT (b (tr + i)))
      (fpath (rhoT ustar) zB (jr - 1 - 1) (zB (jr - 1 - 1))) (jr - 1) hbB,
      framedLBs_eq_flb _ _ _ (by omega), show jr - 1 - 1 + 1 = jr - 1 by omega,
      Multiset.coe_reverse]
    rfl
  have hsplit : (List.range mc).map (LamZ d rh t b tr) =
      (List.range tr).map (LamZ d rh t b tr) ++
        (List.range (jr - 1)).map (fun i => LamZ d rh t b tr (tr + i)) := by
    rw [← map_range_add]; congr 2; omega
  have hTlist : ((List.range tr).map (LamZ d rh t b tr) : Multiset ℚ) =
      ((realT (phiT (min d 2)) (rhoT τd) zT (tr - 1) (zB (jr - 1 - 1)) o : List ℚ) :
        Multiset ℚ) := by
    have e1 : (List.range tr).map (LamZ d rh t b tr) =
        (List.range tr).map (fun i => phiT (min d 2) (rhoT (b i)) (rhoT (b (i + 1)))) := by
      apply List.map_congr_left
      intro i hi
      unfold LamZ
      rw [if_pos (List.mem_range.1 hi)]
    rw [e1]
    unfold realT
    cases o
    · simp only [Bool.false_eq_true, if_false]
      rw [map_pairs_fwd (phiT (min d 2)) (fun i => rhoT (b i))
        (fpath (rhoT τd) zT (tr - 1) (zB (jr - 1 - 1))) tr (fun i hi => hTfwd i hi rfl),
        framedLBs_eq_flb _ _ _ (by omega), show tr - 1 + 1 = tr by omega]
      rfl
    · simp only [if_true]
      rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rhoT (b i))
        (fpath (zB (jr - 1 - 1)) zT (tr - 1) (rhoT τd)) tr (fun i hi => hTrev i hi rfl),
        framedLBs_eq_flb _ _ _ (by omega), show tr - 1 + 1 = tr by omega, Multiset.coe_reverse]
      rfl
  have hxB := bridgeZ_H1 H (lo := kl - 4 * I.u1 - j) (L := j) (by ring) (F := {ustar})
    (by simp) (K := jr - 1) hBW
  have hbend : cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1) ≤
      zB (jr - 1 - 1) := by
    refine le_trans ?_ (hxB (jr - 1 - 1) (by omega))
    unfold cellVal
    apply H.hQUm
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
  have hxT := TZ_H1 H (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := {τd}) (by simp)
    (K := tr - 1) hTB
  have hNT : ((tr - 1 : ℕ) : ℚ) ≤ t * q + 1 := by
    have : ((tr - 1 : ℕ) : ℚ) ≤ tr := by exact_mod_cast Nat.sub_le tr 1
    linarith
  have key := core_BF1 (phiX_mono d rh t) (phiX_symm d rh t) (phiT_mono _) (phiT_symm _)
    (monoShift H.hQUm _) (monoShift H.hQTm _)
    hq hwB hwT hM hM2 hLBe hLTe (NB := jr - 1) (NT := tr - 1) (by omega) hjrq (by omega) hNT
    zB hxB zT hxT hrs hxτ hbend o hD hqu (le_refl (0 : ℚ)) hslack
  rw [hsplit, ← Multiset.coe_add, hTlist, hBlist]
  rw [show q * nd + 21 = q * nd + 0 + 21 by ring]
  rw [add_comm ((realT (phiT (min d 2)) (rhoT τd) zT (tr - 1) (zB (jr - 1 - 1)) o : List ℚ) :
    Multiset ℚ)]
  exact key

set_option maxHeartbeats 16000000 in
/-- **TU core, shape F alone** (`j_r = 1`). -/
theorem coreTU_TF (H : BCtxZ I THR mdl n A kl rh d) {M : ℕ} (hM12 : 12 ≤ M) {j t : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j) (htM : ((M : ℚ) + 2) * I.u1 ≤ t)
    {x : ℚ} (hx : 1 / 2 ≤ x) (hsur : THR < mdl.QU kl - mdl.FT x - rh) (o : Bool) {nd : ℚ}
    (hslack : nd ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M x o) I.u1 0)
    {mc : ℕ} (hm2 : 2 ≤ mc) (htrT : mc ≤ ((Ak n A).filter IsT).card)
    (htrq : (mc : ℚ) ≤ t * (n / 6) + 1) :
    ∃ S : TUStrategy (Ak n A) mc, S.t = mc ∧ S.j = 1 ∧
      DGood ((n : ℚ) / 6 * nd + 21)
        ((((List.range mc).map (LamZ d rh t (bTU S.t S.τ S.w) S.t) : List ℚ) : Multiset ℚ).map
          (((n : ℚ) / 6) * ·)) := by
  classical
  have hq := H.hq
  have hqu := H.hqu
  have hu := H.hu0
  set q : ℚ := (n : ℚ) / 6 with hqdef
  obtain ⟨hne, hrs, τd, hτA, hτT, hcop, hxτ⟩ := setupTU H hx hsur
  set ustar := topEl ((Ak n A).filter IsU) hne with hustar
  have hτTA : τd ∈ (Ak n A).filter IsT := mem_filter.2 ⟨hτA, hτT⟩
  set BW := ((Ak n A).filter IsU) \ {ustar} with hBWdef
  set TB := ((Ak n A).filter IsT) \ {τd} with hTBdef
  have hTBc : TB.card = ((Ak n A).filter IsT).card - 1 := by
    rw [hTBdef, card_sdiff_of_subset (singleton_subset_iff.2 hτTA), card_singleton]
  have hM : 3 ≤ M := by omega
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM2 : 2 ≤ M := by omega
  have hj0 : 0 < j := by
    have : (0 : ℚ) < ((M : ℚ) + 2) * I.u1 := by positivity
    linarith
  have hwB : 1 ≤ j / M * q := H.hw hM2 hjM
  have hwT : 1 ≤ t / M * q := H.hw hM2 htM
  have hLTe : (M : ℚ) * (t / M) = t := by field_simp
  have hD : 2 * (j / M) + t / M ≤ 2 * j / M + t / M := le_of_eq (by ring)
  have hbend0 : cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1) ≤
      mdl.QU kl := by
    unfold cellVal
    apply H.hQUm
    have c2 : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [c2]
    have : ((M : ℚ) - 1) * (j / M) ≤ j := by
      rw [show ((M : ℚ) - 1) * (j / M) = j - j / M by field_simp]
      have : 0 ≤ j / M := div_nonneg hj0.le hMpos.le
      linarith
    have : 0 < I.u1 := hu
    linarith
  unfold boxB boxPS at hslack
  have hBW : 1 - 1 ≤ BW.card := by omega
  have hTB : mc - 1 ≤ TB.card := by omega
  set S := tuStrat (A := Ak n A) (m := mc) hne τd mc 1 o (by omega) le_rfl (by omega) hτA hτT hcop
    hBW hTB with hS
  have hwS : S.w = tuW BW ustar 1 := rfl
  have hτS : S.τ = tuTau TB τd mc o := rfl
  refine ⟨S, rfl, rfl, ?_⟩
  show DGood (q * nd + 21)
    ((((List.range mc).map (LamZ d rh t (bTU mc S.τ S.w) mc) : List ℚ) : Multiset ℚ).map (q * ·))
  set b := bTU mc S.τ S.w with hb
  set zT := zwinT TB (mc - 1) with hzT
  have hbm : b mc = ustar := by
    rw [hb]; unfold bTU; rw [if_neg (lt_irrefl mc), Nat.sub_self, hwS, tu_w_last le_rfl]
  have hbτ : ∀ i, i < mc → b i = S.τ i := fun i hi => by
    rw [hb]; unfold bTU; rw [if_pos hi]
  have hTfwd : ∀ i ≤ mc, o = false → rhoT (b i) =
      fpath (rhoT τd) zT (mc - 1) (rhoT ustar) i := by
    intro i hi ho
    unfold fpath
    by_cases him : i = mc
    · subst him; rw [hbm, if_neg (by omega), if_neg (by omega)]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_pos rfl]
      · rw [tu_τ_pos (by omega), if_neg hi0, if_pos (by omega), hzT, zwinT_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ mc, o = true → rhoT (b i) =
      fpath (rhoT ustar) zT (mc - 1) (rhoT τd) (mc - i) := by
    intro i hi ho
    unfold fpath
    by_cases him : i = mc
    · subst him; rw [hbm, Nat.sub_self, if_pos rfl]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_neg (by omega), if_neg (by omega)]
      · rw [tu_τ_pos (by omega), if_neg (by omega), if_pos (by omega), hzT, zwinT_eq_wget, ho]
        unfold ori
        simp only [if_true]
        congr 3
        omega
  have hTlist : ((List.range mc).map (LamZ d rh t b mc) : Multiset ℚ) =
      ((realT (phiT (min d 2)) (rhoT τd) zT (mc - 1) (rhoT ustar) o : List ℚ) : Multiset ℚ) := by
    have e1 : (List.range mc).map (LamZ d rh t b mc) =
        (List.range mc).map (fun i => phiT (min d 2) (rhoT (b i)) (rhoT (b (i + 1)))) := by
      apply List.map_congr_left
      intro i hi
      unfold LamZ
      rw [if_pos (List.mem_range.1 hi)]
    rw [e1]
    unfold realT
    cases o
    · simp only [Bool.false_eq_true, if_false]
      rw [map_pairs_fwd (phiT (min d 2)) (fun i => rhoT (b i))
        (fpath (rhoT τd) zT (mc - 1) (rhoT ustar)) mc (fun i hi => hTfwd i hi rfl),
        framedLBs_eq_flb _ _ _ (by omega), show mc - 1 + 1 = mc by omega]
      rfl
    · simp only [if_true]
      rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rhoT (b i))
        (fpath (rhoT ustar) zT (mc - 1) (rhoT τd)) mc (fun i hi => hTrev i hi rfl),
        framedLBs_eq_flb _ _ _ (by omega), show mc - 1 + 1 = mc by omega, Multiset.coe_reverse]
      rfl
  have hxT := TZ_H1 H (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := {τd}) (by simp)
    (K := mc - 1) hTB
  have hNT : ((mc - 1 : ℕ) : ℚ) ≤ t * q + 1 := by
    have : ((mc - 1 : ℕ) : ℚ) ≤ mc := by exact_mod_cast Nat.sub_le mc 1
    linarith
  have key := core_TF (φB := phiX d rh t) (φT := phiT (min d 2))
    (GB := fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (GT := fun s => mdl.QT (1 - rh - t - 4 * I.u1 + s))
    (wB := j / M) (wT := t / M) (Mb := M) (Mt := M) (LT := t) (phiT_mono _) (phiT_symm _)
    (monoShift H.hQTm _) hq hwB hwT hM hM2 hLTe
    (NT := mc - 1) (by omega) hNT zT hxT (rs := mdl.QU kl) (a' := x)
    (e' := cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1)) hxτ
    (le_trans hbend0 hrs) o hD hqu (le_refl (0 : ℚ)) hslack
  rw [hTlist, show q * nd + 21 = q * nd + 0 + 21 by ring]
  exact key

end Erdos883.AsymBoxG
