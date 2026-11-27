import Erdos883.AsymBoxT2

/-!
# BoxSound tail (G4), part T3: the box context for the kept set

* `BCtxZ` helper facts (`hqu`, `hu0`, `hSH`, `hw`, window inclusions, sizes of the kept classes:
  `kA A ≤ kA A' + |X|`, `|T_A| ≤ |T_{A'}| + |X|`).
* `bridgeZ_H1`, `TZ_H1` : (H1) for windows of the kept classes, anchored at the original
  `κ_lo - SH` and `1 - ρ_hi - SH`.
* `setupTU`, `setupUU` : the top kept unit `u*` (`Q_U(κ_lo) ≤ ρ̃(u*)`) and its kept defect
  partner (`τ_def` resp. `u'`) with `ρ̃ ≥ x`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

variable {I : Iv} {THR : ℚ} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

namespace BCtxZ

lemma hN1' (H : BCtxZ I THR mdl n A kl rh d) : 0 < I.N1 := by have := H.hN1; omega

lemma hqu (H : BCtxZ I THR mdl n A kl rh d) : 1 ≤ (n : ℚ) / 6 * I.u1 := by
  have hN1pos : (0 : ℚ) < I.N1 := by exact_mod_cast H.hN1'
  have hnN1 : (I.N1 : ℚ) ≤ n := by exact_mod_cast H.hn.1
  unfold Iv.u1; rw [show (n : ℚ) / 6 * (6 / I.N1) = n / I.N1 by field_simp]
  rw [le_div_iff₀ hN1pos]; linarith

lemma hu0 (H : BCtxZ I THR mdl n A kl rh d) : 0 < I.u1 := by
  unfold Iv.u1; have := H.hN1'; positivity

lemma hSH (H : BCtxZ I THR mdl n A kl rh d) : (4 : ℚ) ≤ 4 * I.u1 * (n / 6) := by
  have := SH_q H.hN1' H.hn.1 (n := n); unfold Iv.u1; linarith

lemma hw (H : BCtxZ I THR mdl n A kl rh d) {len : ℚ} {M : ℕ} (hM : 2 ≤ M)
    (hMw : ((M : ℚ) + 2) * I.u1 ≤ len) : 1 ≤ len / M * (n / 6) := by
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hqu := H.hqu
  have hu := H.hu0
  rw [div_mul_eq_mul_div, le_div_iff₀ hMpos, one_mul]
  have h1 : ((M : ℚ) + 2) * I.u1 * (n / 6) ≤ len * (n / 6) :=
    mul_le_mul_of_nonneg_right hMw H.hq.le
  have h2 : ((M : ℚ) + 2) * 1 ≤ ((M : ℚ) + 2) * (n / 6 * I.u1) :=
    mul_le_mul_of_nonneg_left hqu (by positivity)
  nlinarith

lemma hUsub (H : BCtxZ I THR mdl n A kl rh d) : A.filter IsU ⊆ uns n := by
  intro y hy
  rw [mem_filter] at hy
  rw [mem_uns]; exact ⟨H.hA hy.1, hy.2⟩

lemma hTsub (H : BCtxZ I THR mdl n A kl rh d) : A.filter IsT ⊆ tts n := by
  rw [filterT_eq H.hA]; exact inter_subset_left

lemma hqbig (H : BCtxZ I THR mdl n A kl rh d) : (6000000 : ℚ) ≤ n / 6 := by
  have : (37182145 : ℚ) ≤ n := by exact_mod_cast H.hnP
  linarith

/-- `cR n` is tiny against `q / 240`. -/
lemma hcRq (H : BCtxZ I THR mdl n A kl rh d) : cR * n + 2 ≤ (n : ℚ) / 6 / 300 := by
  have := H.hqbig
  have : (0 : ℚ) ≤ n := by positivity
  unfold cR; nlinarith

lemma hkq (H : BCtxZ I THR mdl n A kl rh d) : (n : ℚ) / 6 / 20 ≤ kA A := by
  have h1 := H.hkl; have h2 := H.hkl0; have hq := H.hq
  nlinarith

end BCtxZ

/-- Classes of the kept set lose at most `|X|` elements. -/
lemma card_filter_Ak (n : ℕ) (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (A.filter P).card ≤ ((Ak n A).filter P).card + (Xbad n (Dd n A) A).card := by
  classical
  have : A.filter P ⊆ (Ak n A).filter P ∪ Xbad n (Dd n A) A := by
    intro y hy
    rw [mem_union, mem_filter]
    by_cases hx : y ∈ Xbad n (Dd n A) A
    · exact Or.inr hx
    · exact Or.inl ⟨mem_Ak.2 ⟨(mem_filter.1 hy).1, hx⟩, (mem_filter.1 hy).2⟩
  exact (card_le_card this).trans (card_union_le _ _)

lemma card_filter_Ak_le (n : ℕ) (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Ak n A).filter P).card ≤ (A.filter P).card :=
  card_le_card (filter_subset_filter _ (Ak_sub n A))

/-! ## Anchored windows -/

/-- (H1) for a bridge window `(A' ∩ U) ∖ F`, `|F| ≤ 2`, anchored at `κ_lo - SH`. -/
lemma bridgeZ_H1 (H : BCtxZ I THR mdl n A kl rh d) {lo L : ℚ} (hL : lo + L = kl - 4 * I.u1)
    {F : Finset ℕ} (hF : F.card ≤ 2) {K : ℕ} (hK : K ≤ (((Ak n A).filter IsU) \ F).card) :
    ∀ r < K, (fun s => mdl.QU (lo + s)) (L - ((K : ℚ) - 1 - r) / (n / 6)) ≤
      zwinT (((Ak n A).filter IsU) \ F) K r := by
  have hpos : (lo + L) * (n / 6) ≤ ((A.filter IsU).card : ℚ) - F.card := by
    rw [hL]
    have h1 := H.hkl
    have h2 := H.hSH
    have hF' : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF
    unfold kA at h1
    nlinarith
  exact kept_H1 IsU (fun y h => Or.inr h) H.hUsub hK H.hQU H.hq hpos

/-- (H1) for a `T` window `(A' ∩ T) ∖ F`, `|F| ≤ 1`, anchored at `1 - ρ_hi - SH`. -/
lemma TZ_H1 (H : BCtxZ I THR mdl n A kl rh d) {lo L : ℚ} (hL : lo + L = 1 - rh - 4 * I.u1)
    {F : Finset ℕ} (hF : F.card ≤ 1) {K : ℕ} (hK : K ≤ (((Ak n A).filter IsT) \ F).card) :
    ∀ r < K, (fun s => mdl.QT (lo + s)) (L - ((K : ℚ) - 1 - r) / (n / 6)) ≤
      zwinT (((Ak n A).filter IsT) \ F) K r := by
  have hpos : (lo + L) * (n / 6) ≤ ((A.filter IsT).card : ℚ) - F.card := by
    rw [hL]
    have h1 := H.hTA
    have h2 := H.hSH
    have hF' : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF
    nlinarith
  exact kept_H1 IsT (fun y h => Or.inl h) H.hTsub hK H.hQT H.hq hpos

/-! ## `u*` and the defect partners -/

lemma rankin_T (n : ℕ) : (#((tts n).filter fun τ => rho5 τ < 1 / 2) : ℚ) ≤ cR * n := by
  have h := rankinHalf_le n Tc
  have hsub : (tts n).filter (fun τ => rho5 τ < 1 / 2) ⊆ {x ∈ Icc 1 n | Tc x ∧ rho5 x ≤ 1 / 2} := by
    intro y hy
    rw [tts_eq, filter_filter, mem_filter] at hy
    rw [mem_filter]; exact ⟨hy.1, hy.2.1, hy.2.2.le⟩
  have : (#((tts n).filter fun τ => rho5 τ < 1 / 2) : ℚ) ≤
      #{x ∈ Icc 1 n | Tc x ∧ rho5 x ≤ 1 / 2} := by exact_mod_cast card_le_card hsub
  unfold cR; linarith

lemma rankin_U (n : ℕ) : (#((uns n).filter fun τ => rho5 τ < 1 / 2) : ℚ) ≤ cR * n := by
  have h := rankinHalf_le n Uc
  have hsub : (uns n).filter (fun τ => rho5 τ < 1 / 2) ⊆ {x ∈ Icc 1 n | Uc x ∧ rho5 x ≤ 1 / 2} := by
    intro y hy
    rw [uns_eq, filter_filter, mem_filter] at hy
    rw [mem_filter]; exact ⟨hy.1, hy.2.1, hy.2.2.le⟩
  have : (#((uns n).filter fun τ => rho5 τ < 1 / 2) : ℚ) ≤
      #{x ∈ Icc 1 n | Uc x ∧ rho5 x ≤ 1 / 2} := by exact_mod_cast card_le_card hsub
  unfold cR; linarith

/-- The top kept unit dominates `Q_U(κ_lo)`. -/
theorem setup_top (H : BCtxZ I THR mdl n A kl rh d) :
    ∃ hne : ((Ak n A).filter IsU).Nonempty, mdl.QU kl ≤ rho5 (topEl _ hne) := by
  have hq := H.hq
  have hk : kl * (n / 6) ≤ ((A.filter IsU).card : ℚ) := H.hkl
  have hkq := H.hkq
  have hcR := H.hcRq
  have hneA : (A.filter IsU).Nonempty := by
    apply card_pos.1
    have : (0 : ℚ) < (A.filter IsU).card := by unfold kA at hkq; linarith
    exact_mod_cast this
  set u0 := topEl (A.filter IsU) hneA
  have h0 : mdl.QU kl ≤ rhoT u0 := topEl_valueV H.hUsub hneA H.hQU hk
  have hhalf : 1 / 2 ≤ rho5 u0 := top_rho_half H.hA hneA (by unfold kA at hkq; linarith)
  have hu0' : u0 ∈ (Ak n A).filter IsU := by
    have := mem_filter.1 (topEl_mem _ hneA)
    exact mem_filter.2 ⟨mem_Ak_of_half this.1 hhalf, this.2⟩
  refine ⟨⟨u0, hu0'⟩, ?_⟩
  rw [rhoT_eq hhalf] at h0
  exact h0.trans (rho_le_topEl _ hu0')

theorem setupTU (H : BCtxZ I THR mdl n A kl rh d) {x : ℚ} (hx : 1 / 2 ≤ x)
    (hsur : THR < mdl.QU kl - mdl.FT x - rh) :
    ∃ hne : ((Ak n A).filter IsU).Nonempty, mdl.QU kl ≤ rhoT (topEl _ hne) ∧
      ∃ τd, τd ∈ Ak n A ∧ IsT τd ∧ Nat.Coprime (topEl _ hne) τd ∧ x ≤ rhoT τd := by
  obtain ⟨hne, hrs⟩ := setup_top H
  refine ⟨hne, hrs.trans (rho5_le_rhoT _), ?_⟩
  have hu := mem_filter.1 (topEl_mem _ hne)
  have huA := Ak_sub n A hu.1
  obtain ⟨hu0, hun⟩ := pos_of_mem H.hA huA
  have hW := omega_of_iv H.hC H.hn hu0 hun
  obtain ⟨τ, hτA, hτT, hcop, hxτ⟩ := tu_partner_Z (A := A) hu0 (coprime6_of_U hu.2) hrs hW hx
    (H.hFT x) (rankin_T n) H.hrh hsur H.hthr.1 H.hn0
  exact ⟨τ, mem_Ak_of_half hτA (by linarith), hτT, hcop, hxτ.trans (rho5_le_rhoT _)⟩

theorem setupUU (H : BCtxZ I THR mdl n A kl rh d) {y : ℚ} (hy : 1 / 2 ≤ y)
    (hsur : THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl)) :
    ∃ hne : ((Ak n A).filter IsU).Nonempty, mdl.QU kl ≤ rhoT (topEl _ hne) ∧
      ∃ u', u' ∈ Ak n A ∧ IsU u' ∧ u' ≠ topEl _ hne ∧ Nat.Coprime (topEl _ hne) u' ∧
        y ≤ rhoT u' := by
  obtain ⟨hne, hrs⟩ := setup_top H
  refine ⟨hne, hrs.trans (rho5_le_rhoT _), ?_⟩
  have hu := mem_filter.1 (topEl_mem _ hne)
  have huA := Ak_sub n A hu.1
  obtain ⟨hu0, hun⟩ := pos_of_mem H.hA huA
  have hW := omega_of_iv H.hC H.hn hu0 hun
  obtain ⟨v, hvA, hvU, hne', hcop, hyv⟩ := uu_partner_Z (A := A) H.hA hu0 hrs hW hy
    (H.hFU y) (rankin_U n) H.hkl hsur H.hthr.2 H.hn0
  exact ⟨v, mem_Ak_of_half hvA (by linarith), hvU, hne', hcop, hyv.trans (rho5_le_rhoT _)⟩

end Erdos883.AsymBoxG
