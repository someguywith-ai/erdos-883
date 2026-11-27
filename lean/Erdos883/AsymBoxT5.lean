import Erdos883.AsymBoxT4

/-!
# BoxSound tail (G4), part T5: the UU and UU0 cores on the kept set

F6's UU / UU0 box arguments (`MidSoundB5`, `MidSoundB6` via G3's `AsymBoxC5`, `C6`) with the capped
values, strategies in the kept set, conclusion = goodness of the capped core list:
* `coreUU_BF` : any split `(t', j_r)`, `t' ≥ 1`, `j_r ≥ 4`, `t' ≤ t q + 1`, `j_r - 2 ≤ j q + 1`;
* `coreUU_TF` : `(t', j_r) = (m_c - 1, 2)`;
* `coreUU0` : F5's `uu0Strat`, `m_c + 1 ≤ k'`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

variable {I : Iv} {THR : ℚ} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

set_option maxHeartbeats 16000000 in
/-- **UU core, shape B + F.** -/
theorem coreUU_BF (H : BCtxZ I THR mdl n A kl rh d) {M : ℕ} (hM12 : 12 ≤ M) {j t : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j) (htM : ((M : ℚ) + 2) * I.u1 ≤ t)
    {y : ℚ} (hy : 1 / 2 ≤ y) (hsur : THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl)) (o : Bool)
    {nd : ℚ} (hslack : nd ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M y o) I.u1 0)
    {mc t' jr : ℕ} (hm : t' + jr = mc + 1) (htr1 : 1 ≤ t') (hjr4 : 4 ≤ jr)
    (hjrk : jr ≤ kA (Ak n A)) (htrT : t' ≤ ((Ak n A).filter IsT).card)
    (htrq : (t' : ℚ) ≤ t * (n / 6) + 1) (hjrq : ((jr - 1 - 1 : ℕ) : ℚ) ≤ j * (n / 6) + 1) :
    ∃ S : UUStrategy (Ak n A) mc, S.t = t' ∧ S.j = jr ∧
      DGood ((n : ℚ) / 6 * nd + 21)
        ((((List.range mc).map (LamZ d rh t (bUU S.t S.u' S.τ S.w) (uuE S.t)) : List ℚ) :
          Multiset ℚ).map (((n : ℚ) / 6) * ·)) := by
  classical
  have hq := H.hq
  have hqu := H.hqu
  have hu := H.hu0
  set q : ℚ := (n : ℚ) / 6 with hqdef
  obtain ⟨hne, hrs, u', hu'A, hu'U, hne', hcop, hyu⟩ := setupUU H hy hsur
  set ustar := topEl ((Ak n A).filter IsU) hne with hustar
  have hu'mem : u' ∈ (Ak n A).filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := ((Ak n A).filter IsU) \ {ustar, u'} with hBWdef
  set TB := (Ak n A).filter IsT with hTBdef
  have hBWc : BW.card = kA (Ak n A) - 2 := card_UA_erase2 hne hu'mem hne'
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
  set jj := jr - 1 with hjjdef
  have hBW : jr - 2 ≤ BW.card := by omega
  set S := uuStrat (A := Ak n A) (m := mc) hne u' t' jr o (by omega) hm hu'A hu'U hne' hcop hBW
    htrT with hS
  have hwS : S.w = tuW BW ustar jj := rfl
  have hτS : S.τ = uuTau TB t' o := rfl
  refine ⟨S, rfl, rfl, ?_⟩
  show DGood (q * nd + 21)
    ((((List.range mc).map (LamZ d rh t (bUU t' u' S.τ S.w) (uuE t')) : List ℚ) :
      Multiset ℚ).map (q * ·))
  set b := bUU t' u' S.τ S.w with hb
  have huuE : uuE t' = t' + 1 := by unfold uuE; rw [if_neg (by omega)]
  rw [huuE]
  have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
  have hbτ : ∀ i, 1 ≤ i → i ≤ t' → b i = S.τ (i - 1) := fun i h1 h2 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_pos h2]
  have hbw : ∀ i, t' + 1 ≤ i → b i = S.w (i - 1 - t') := fun i h1 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]
  set zB := zwinT BW (jj - 1) with hzB
  set zT := zwinT TB t' with hzT
  have hw0 : rhoT (b (t' + 1)) = zB (jj - 1 - 1) := by
    rw [hbw (t' + 1) le_rfl, show t' + 1 - 1 - t' = 0 by omega, hwS, tu_w_zero (by omega), hzB,
      zwinT_eq_wget]
    congr 2
  have hbB : ∀ i ≤ jj - 1, rhoT (b (t' + 1 + i)) =
      fpath (rhoT ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) (jj - 1 - i) := by
    intro i hi
    rw [hbw (t' + 1 + i) (by omega), show t' + 1 + i - 1 - t' = i by omega, hwS]
    unfold fpath
    by_cases hi1 : i = jj - 1
    · rw [if_pos (by omega), hi1, tu_w_last (by omega)]
    · rw [if_neg (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by omega), tu_w_zero (by omega), hzB, zwinT_eq_wget]
        congr 2
      · rw [if_pos (by omega), tu_w_mid (by omega) (by omega), hzB, zwinT_eq_wget]
        congr 3
        omega
  have hTfwd : ∀ i ≤ t' + 1, o = false → rhoT (b i) =
      fpath (rhoT u') zT t' (zB (jj - 1 - 1)) i := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t' + 1
    · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_pos rfl]
      · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
        unfold uuTau
        rw [zwinT_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ t' + 1, o = true → rhoT (b i) =
      fpath (zB (jj - 1 - 1)) zT t' (rhoT u') (t' + 1 - i) := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t' + 1
    · subst hit; rw [hw0, Nat.sub_self, if_pos rfl]
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_neg (by omega), if_neg (by omega)]
      · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
        unfold uuTau
        rw [zwinT_eq_wget, ho]
        unfold ori
        simp only [if_true]
        congr 3
        omega
  have hBlist : ((List.range (jj - 1)).map (fun i => LamZ d rh t b (t' + 1) (t' + 1 + i)) :
      Multiset ℚ) =
      ((framedLBs (phiX d rh t) (rhoT ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) : List ℚ) :
        Multiset ℚ) := by
    have e1 : (List.range (jj - 1)).map (fun i => LamZ d rh t b (t' + 1) (t' + 1 + i)) =
        (List.range (jj - 1)).map
          (fun i => phiX d rh t (rhoT (b (t' + 1 + i))) (rhoT (b (t' + 1 + (i + 1))))) := by
      apply List.map_congr_left
      intro i hi
      unfold LamZ
      rw [if_neg (by omega)]
      rfl
    rw [e1, map_pairs_rev (phiX d rh t) (phiX_symm d rh t) (fun i => rhoT (b (t' + 1 + i)))
      (fpath (rhoT ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1))) (jj - 1) hbB,
      framedLBs_eq_flb _ _ _ (by omega), show jj - 1 - 1 + 1 = jj - 1 by omega,
      Multiset.coe_reverse]
    rfl
  have hTlist : ((List.range (t' + 1)).map (LamZ d rh t b (t' + 1)) : Multiset ℚ) =
      ((realT (phiT (min d 2)) (rhoT u') zT t' (zB (jj - 1 - 1)) o : List ℚ) : Multiset ℚ) := by
    have e1 : (List.range (t' + 1)).map (LamZ d rh t b (t' + 1)) =
        (List.range (t' + 1)).map (fun i => phiT (min d 2) (rhoT (b i)) (rhoT (b (i + 1)))) := by
      apply List.map_congr_left
      intro i hi
      unfold LamZ
      rw [if_pos (List.mem_range.1 hi)]
    rw [e1]
    unfold realT
    cases o
    · simp only [Bool.false_eq_true, if_false]
      rw [map_pairs_fwd (phiT (min d 2)) (fun i => rhoT (b i))
        (fpath (rhoT u') zT t' (zB (jj - 1 - 1))) (t' + 1) (fun i hi => hTfwd i hi rfl),
        framedLBs_eq_flb _ _ _ htr1]
      rfl
    · simp only [if_true]
      rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rhoT (b i))
        (fpath (zB (jj - 1 - 1)) zT t' (rhoT u')) (t' + 1) (fun i hi => hTrev i hi rfl),
        framedLBs_eq_flb _ _ _ htr1, Multiset.coe_reverse]
      rfl
  have hsplit : (List.range mc).map (LamZ d rh t b (t' + 1)) =
      (List.range (t' + 1)).map (LamZ d rh t b (t' + 1)) ++
        (List.range (jj - 1)).map (fun i => LamZ d rh t b (t' + 1) (t' + 1 + i)) := by
    rw [← map_range_add]; congr 2; omega
  have hxB := bridgeZ_H1 H (lo := kl - 4 * I.u1 - j) (L := j) (by ring) (F := {ustar, u'})
    card_le_two (K := jj - 1) (by rw [← hBWdef]; omega)
  rw [← hBWdef] at hxB
  have hbend : cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1) ≤
      zB (jj - 1 - 1) := by
    refine le_trans ?_ (hxB (jj - 1 - 1) (by omega))
    unfold cellVal
    apply H.hQUm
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
  have hxT0 := TZ_H1 H (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := ∅) (by simp)
    (K := t') (by rw [sdiff_empty]; exact htrT)
  rw [sdiff_empty] at hxT0
  have hjrq' : ((jj - 1 : ℕ) : ℚ) ≤ j * q + 1 := by rw [hjjdef]; exact hjrq
  have key := core_BF1 (phiX_mono d rh t) (phiX_symm d rh t) (phiT_mono _) (phiT_symm _)
    (monoShift H.hQUm _) (monoShift H.hQTm _)
    hq hwB hwT hM hM2 hLBe hLTe (NB := jj - 1) (NT := t') (by omega) hjrq' htr1 htrq
    zB hxB zT hxT0 hrs hyu hbend o hD hqu (le_refl (0 : ℚ)) hslack
  rw [hsplit, ← Multiset.coe_add, hTlist, hBlist]
  rw [show q * nd + 21 = q * nd + 0 + 21 by ring]
  rw [add_comm ((realT (phiT (min d 2)) (rhoT u') zT t' (zB (jj - 1 - 1)) o : List ℚ) :
    Multiset ℚ)]
  exact key

set_option maxHeartbeats 16000000 in
/-- **UU core, shape F alone** (`j_r = 2`). -/
theorem coreUU_TF (H : BCtxZ I THR mdl n A kl rh d) {M : ℕ} (hM12 : 12 ≤ M) {j t : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j) (htM : ((M : ℚ) + 2) * I.u1 ≤ t)
    {y : ℚ} (hy : 1 / 2 ≤ y) (hsur : THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl)) (o : Bool)
    {nd : ℚ} (hslack : nd ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M y o) I.u1 0)
    {mc : ℕ} (hm2 : 2 ≤ mc) (htrT : mc - 1 ≤ ((Ak n A).filter IsT).card)
    (htrq : ((mc - 1 : ℕ) : ℚ) ≤ t * (n / 6) + 1) :
    ∃ S : UUStrategy (Ak n A) mc, S.t = mc - 1 ∧ S.j = 2 ∧
      DGood ((n : ℚ) / 6 * nd + 21)
        ((((List.range mc).map (LamZ d rh t (bUU S.t S.u' S.τ S.w) (uuE S.t)) : List ℚ) :
          Multiset ℚ).map (((n : ℚ) / 6) * ·)) := by
  classical
  have hq := H.hq
  have hqu := H.hqu
  have hu := H.hu0
  set q : ℚ := (n : ℚ) / 6 with hqdef
  obtain ⟨hne, hrs, u', hu'A, hu'U, hne', hcop, hyu⟩ := setupUU H hy hsur
  set ustar := topEl ((Ak n A).filter IsU) hne with hustar
  have hu'mem : u' ∈ (Ak n A).filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := ((Ak n A).filter IsU) \ {ustar, u'} with hBWdef
  set TB := (Ak n A).filter IsT with hTBdef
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
    linarith
  unfold boxB boxPS at hslack
  set tr := mc - 1 with htr
  have hBW : 2 - 2 ≤ BW.card := by omega
  set S := uuStrat (A := Ak n A) (m := mc) hne u' tr 2 o le_rfl (by omega) hu'A hu'U hne' hcop
    hBW htrT with hS
  have hwS : S.w = tuW BW ustar (2 - 1) := rfl
  have hτS : S.τ = uuTau TB tr o := rfl
  refine ⟨S, rfl, rfl, ?_⟩
  show DGood (q * nd + 21)
    ((((List.range mc).map (LamZ d rh t (bUU tr u' S.τ S.w) (uuE tr)) : List ℚ) :
      Multiset ℚ).map (q * ·))
  set b := bUU tr u' S.τ S.w with hb
  have huuE : uuE tr = tr + 1 := by unfold uuE; rw [if_neg (by omega)]
  rw [huuE]
  have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
  have hbτ : ∀ i, 1 ≤ i → i ≤ tr → b i = S.τ (i - 1) := fun i h1 h2 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_pos h2]
  have hbw : ∀ i, tr + 1 ≤ i → b i = S.w (i - 1 - tr) := fun i h1 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]
  set zT := zwinT TB tr with hzT
  have hbe : b (tr + 1) = ustar := by
    rw [hbw (tr + 1) le_rfl, show tr + 1 - 1 - tr = 0 by omega, hwS, tu_w_last le_rfl]
  have hTfwd : ∀ i ≤ tr + 1, o = false → rhoT (b i) =
      fpath (rhoT u') zT tr (rhoT ustar) i := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = tr + 1
    · subst hit; rw [hbe, if_neg (by omega), if_neg (by omega)]
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_pos rfl]
      · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
        unfold uuTau
        rw [zwinT_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ tr + 1, o = true → rhoT (b i) =
      fpath (rhoT ustar) zT tr (rhoT u') (tr + 1 - i) := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = tr + 1
    · subst hit; rw [hbe, Nat.sub_self, if_pos rfl]
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_neg (by omega), if_neg (by omega)]
      · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
        unfold uuTau
        rw [zwinT_eq_wget, ho]
        unfold ori
        simp only [if_true]
        congr 3
        omega
  have htr1 : 1 ≤ tr := by omega
  have hTlist : ((List.range mc).map (LamZ d rh t b (tr + 1)) : Multiset ℚ) =
      ((realT (phiT (min d 2)) (rhoT u') zT tr (rhoT ustar) o : List ℚ) : Multiset ℚ) := by
    have e0 : mc = tr + 1 := by omega
    have e1 : (List.range mc).map (LamZ d rh t b (tr + 1)) =
        (List.range (tr + 1)).map (fun i => phiT (min d 2) (rhoT (b i)) (rhoT (b (i + 1)))) := by
      rw [e0]
      apply List.map_congr_left
      intro i hi
      unfold LamZ
      rw [if_pos (List.mem_range.1 hi)]
    rw [e1]
    unfold realT
    cases o
    · simp only [Bool.false_eq_true, if_false]
      rw [map_pairs_fwd (phiT (min d 2)) (fun i => rhoT (b i))
        (fpath (rhoT u') zT tr (rhoT ustar)) (tr + 1) (fun i hi => hTfwd i hi rfl),
        framedLBs_eq_flb _ _ _ htr1]
      rfl
    · simp only [if_true]
      rw [map_pairs_rev (phiT (min d 2)) (phiT_symm _) (fun i => rhoT (b i))
        (fpath (rhoT ustar) zT tr (rhoT u')) (tr + 1) (fun i hi => hTrev i hi rfl),
        framedLBs_eq_flb _ _ _ htr1, Multiset.coe_reverse]
      rfl
  have hxT0 := TZ_H1 H (lo := 1 - rh - t - 4 * I.u1) (L := t) (by ring) (F := ∅) (by simp)
    (K := tr) (by rw [sdiff_empty]; exact htrT)
  rw [sdiff_empty] at hxT0
  have key := core_TF (φB := phiX d rh t) (φT := phiT (min d 2))
    (GB := fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (GT := fun s => mdl.QT (1 - rh - t - 4 * I.u1 + s))
    (wB := j / M) (wT := t / M) (Mb := M) (Mt := M) (LT := t) (phiT_mono _) (phiT_symm _)
    (monoShift H.hQTm _) hq hwB hwT hM hM2 hLTe
    (NT := tr) htr1 htrq zT hxT0 (rs := mdl.QU kl) (a' := y)
    (e' := cellVal (fun s => mdl.QU (kl - 4 * I.u1 - j + s)) (j / M) (M - 1)) hyu
    (le_trans hbend0 hrs) o hD hqu (le_refl (0 : ℚ)) hslack
  rw [hTlist, show q * nd + 21 = q * nd + 0 + 21 by ring]
  exact key

set_option maxHeartbeats 16000000 in
/-- **UU0 core** (`uu0Strat`, `m_c + 1 ≤ k'`). -/
theorem coreUU0 (H : BCtxZ I THR mdl n A kl rh d) {M : ℕ} (hM : 2 ≤ M) {j : ℚ}
    (hjM : ((M : ℚ) + 2) * I.u1 ≤ j)
    {y : ℚ} (hy : 1 / 2 ≤ y) (hsur : THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl))
    {nd : ℚ} (hslack : nd ≤ slackPv K0 (boxB0 mdl I.u1 kl rh d j M y) I.u1 0)
    {mc : ℕ} (hm2 : 2 ≤ mc) (hmk : mc + 1 ≤ kA (Ak n A))
    (hNB : ((mc - 1 : ℕ) : ℚ) ≤ j * (n / 6) + 1) :
    ∃ S : UUStrategy (Ak n A) mc, S.t = 0 ∧ S.j = mc + 1 ∧
      DGood ((n : ℚ) / 6 * nd + 21)
        ((((List.range mc).map (LamZ d rh 0 (bUU S.t S.u' S.τ S.w) (uuE S.t)) : List ℚ) :
          Multiset ℚ).map (((n : ℚ) / 6) * ·)) := by
  classical
  have hq := H.hq
  have hqu := H.hqu
  have hu := H.hu0
  set q : ℚ := (n : ℚ) / 6 with hqdef
  obtain ⟨hne, hrs, u', hu'A, hu'U, hne', hcop, hyu⟩ := setupUU H hy hsur
  set ustar := topEl ((Ak n A).filter IsU) hne with hustar
  have hu'mem : u' ∈ (Ak n A).filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := ((Ak n A).filter IsU) \ {ustar, u'} with hBWdef
  have hBWc : BW.card = kA (Ak n A) - 2 := card_UA_erase2 hne hu'mem hne'
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hj0 : 0 < j := by
    have : (0 : ℚ) < ((M : ℚ) + 2) * I.u1 := by positivity
    linarith
  have hwB : 1 ≤ j / M * q := H.hw hM hjM
  have hLBe : (M : ℚ) * (j / M) = j := by field_simp
  have hDle : j / M ≤ j / M + 0 / M := by simp
  unfold boxB0 at hslack
  have hBW : mc - 1 ≤ BW.card := by omega
  set S := uu0Strat (A := Ak n A) (m := mc) hne u' (by omega) hu'A hu'U hne' hcop hBW with hS
  have hwS : S.w = uu0W BW ustar (mc - 1) := rfl
  refine ⟨S, rfl, rfl, ?_⟩
  show DGood (q * nd + 21)
    ((((List.range mc).map (LamZ d rh 0 (bUU 0 u' S.τ S.w) (uuE 0)) : List ℚ) :
      Multiset ℚ).map (q * ·))
  set b := bUU 0 u' S.τ S.w with hb
  have huuE : uuE 0 = 0 := rfl
  rw [huuE]
  have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
  have hbi : ∀ i, 1 ≤ i → b i = S.w (i - 1) := by
    intro i hi; rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]; rfl
  set zB := zwinT BW (mc - 1) with hzB
  have hpath : ∀ i ≤ mc, rhoT (b i) = fpath (rhoT u') zB (mc - 1) (rhoT ustar) i := by
    intro i hi
    unfold fpath
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hb0, if_pos rfl]
    · rw [hbi i hpos, hwS, if_neg (by omega)]
      unfold uu0W
      by_cases him : i ≤ mc - 1
      · rw [if_pos (by omega), if_pos him, hzB, zwinT_eq_wget]
      · rw [if_neg (by omega), if_neg him]
  have hlist : (List.range mc).map (LamZ d rh 0 b 0) =
      framedLBs (phiX d rh 0) (rhoT u') zB (mc - 1) (rhoT ustar) := by
    have e1 : (List.range mc).map (LamZ d rh 0 b 0) =
        (List.range mc).map (fun i => phiX d rh 0 (rhoT (b i)) (rhoT (b (i + 1)))) := by
      apply List.map_congr_left
      intro i _
      unfold LamZ; simp
    rw [e1, map_pairs_fwd (phiX d rh 0) (fun i => rhoT (b i))
      (fpath (rhoT u') zB (mc - 1) (rhoT ustar)) mc hpath,
      framedLBs_eq_flb _ _ _ (by omega), show mc - 1 + 1 = mc by omega]
    rfl
  have hxB0 := bridgeZ_H1 H (lo := kl - 4 * I.u1 - j) (L := j) (by ring) (F := {ustar, u'})
    card_le_two (K := mc - 1) hBW
  have key := core_F (phiX_mono d rh 0) (phiX_symm d rh 0) (monoShift H.hQUm _) hq hwB hM hLBe
    (NB := mc - 1) (by omega) hNB zB hxB0 hyu hrs hDle hqu (le_refl (0 : ℚ)) hslack
  rw [hlist, show q * nd + 21 = q * nd + 0 + 21 by ring]
  exact key

end Erdos883.AsymBoxG
