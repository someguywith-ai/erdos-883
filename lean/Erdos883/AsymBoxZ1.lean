import Erdos883.AsymBoxFinal
import Erdos883.AsymZ2Tail

/-!
# BoxSound tail (G3), part Z1: infrastructure for `n ≥ P7`

* `cntU_eps`, `cntT_eps`, `mdlB_qvalidV_U/T`, `mdlB_massV_U/T` : P1's model `mdlB c` is valid for the
  capped values `ρ̃ = max(ρ₅, 1/2)` at **every** `n` with `6/n ≤ c.u` and `#(Z₁∪Z₂) ≤ ε n`
  (`ZBoundAt`'s first two clauses), in rank form (`QValidV`) and in mass form.
* `Xbad n D A` : the **adaptive discard set** — odd vertices of `A` with `ρ₅ < 1/2` and
  `Rcnt(ρ₅) ≤ D`. `Xbad_card_le_D` (`|X| ≤ D`, so the budget `k + |T_A| ≥ m + 1 + D` survives),
  `Xbad_card_le_R` (`|X| ≤ Rcnt(1/2) ≤ cR n`), `Xbad_below` (every discarded vertex lies strictly
  below every kept odd vertex in `ρ₅`), `kept_tail` (kept vertices with `ρ₅ < 1/2` satisfy the
  hypothesis `D + 1 ≤ Rcnt(ρ₅)` of G2's `tail_good`).
* `rk_offset` : ranks in the class `V` of kept vertices are shifted up by `|X|`, so windows of the
  kept set stay anchored at the **original** `κ_lo − SH` (no window shift is needed).
* `tu_partner_Z`, `uu_partner_Z` : Prop 9.2 with `ρ̃`-masses; the partner has `ρ₅ ≥ x ≥ 1/2`
  (so it is never discarded), paid by the existence-threshold margin `THR·q ≥ 2^W/2 + #Z`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.AsymSound Erdos883.AsymZ2

/-! ## `mdlB` is valid for `ρ̃` -/

theorem cntU_eps {n : ℕ} (hn0 : 0 < n) {eps aU : ℚ}
    (hZ : (#{x ∈ Icc 1 n | Uc x ∧ Zexc x} : ℚ) ≤ eps * n)
    (haU : 533 * (6 / (n : ℚ)) + 6 * eps ≤ aU) {y : ℚ} (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aU + 2 * gsum Box.VALS y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_split n Uc ht
  have h2 := crt_units_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  rw [vals_gsum]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (533 : ℚ) + eps * n ≤ (n : ℚ) / 6 * aU := by
    have := mul_le_mul_of_nonneg_left haU (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (533 * (6 / n) + 6 * eps) = 533 + eps * n by field_simp] at this
    exact this
  nlinarith

theorem cntT_eps {n : ℕ} (hn0 : 0 < n) {eps aT : ℚ}
    (hZ : (#{x ∈ Icc 1 n | Tc x ∧ Zexc x} : ℚ) ≤ eps * n)
    (haT : 400 * (6 / (n : ℚ)) + 6 * eps ≤ aT) {y : ℚ} (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aT + 1 * gsum Box.VALS y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_split n Tc ht
  have h2 := crt_T_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  rw [vals_gsum]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (400 : ℚ) + eps * n ≤ (n : ℚ) / 6 * aT := by
    have := mul_le_mul_of_nonneg_left haT (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (400 * (6 / n) + 6 * eps) = 400 + eps * n by field_simp] at this
    exact this
  nlinarith

/-- Hypotheses on a box context for the `ρ̃`-validity of `mdlB` at `n`. -/
structure ZValidAt (c : Box.Ctx) (n : ℕ) : Prop where
  hn0 : 0 < n
  hu : 6 / (n : ℚ) ≤ c.u
  hcU : 533 ≤ c.K.cU
  hcT : 400 ≤ c.K.cT
  heps : 0 ≤ c.K.eps
  hZU : (#{x ∈ Icc 1 n | Uc x ∧ Zexc x} : ℚ) ≤ c.K.eps * n
  hZT : (#{x ∈ Icc 1 n | Tc x ∧ Zexc x} : ℚ) ≤ c.K.eps * n

namespace ZValidAt

variable {c : Box.Ctx} {n : ℕ}

lemma haU (H : ZValidAt c n) : 533 * (6 / (n : ℚ)) + 6 * c.K.eps ≤ c.aU := by
  show _ ≤ 6 * c.K.eps + c.K.cU * c.u
  have h0 : (0 : ℚ) ≤ 6 / (n : ℚ) := by have := H.hn0; positivity
  have : 533 * (6 / (n : ℚ)) ≤ c.K.cU * c.u := mul_le_mul H.hcU H.hu h0 (by linarith [H.hcU])
  linarith

lemma haT (H : ZValidAt c n) : 400 * (6 / (n : ℚ)) + 6 * c.K.eps ≤ c.aT := by
  show _ ≤ 6 * c.K.eps + c.K.cT * c.u
  have h0 : (0 : ℚ) ≤ 6 / (n : ℚ) := by have := H.hn0; positivity
  have : 400 * (6 / (n : ℚ)) ≤ c.K.cT * c.u := mul_le_mul H.hcT H.hu h0 (by linarith [H.hcT])
  linarith

lemma hq (H : ZValidAt c n) : (0 : ℚ) < n / 6 := by
  have : (0 : ℚ) < n := by exact_mod_cast H.hn0
  positivity

lemma haU0 (H : ZValidAt c n) : 0 ≤ c.aU := le_trans (by have := H.hn0; have := H.heps; positivity) H.haU
lemma haT0 (H : ZValidAt c n) : 0 ≤ c.aT := le_trans (by have := H.hn0; have := H.heps; positivity) H.haT

end ZValidAt

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
/-- **Unit quantiles of `mdlB` are valid for `ρ̃`.** -/
theorem mdlB_qvalidV_U {c : Box.Ctx} {n : ℕ} (H : ZValidAt c n) :
    QValidV (uns n) ((n : ℚ) / 6) (mdlB c).QU rhoT := by
  have eU : ∀ s, (mdlB c).QU s = Qr c.aU 2 s (9 / 10) Box.VALS 0 := fun s => Qm_eq_Qr _ _ _
  rw [uns_eq]
  refine qvalidV_of_count Uc (mdlB c).QU rhoT (fun x y h => rhoT_mono h) (fun s => ?_)
  rw [eU]
  exact Qr_valid' vals_shape H.hq H.haU0 (by norm_num)
    (fun y => (#{x ∈ Icc 1 n | Uc x ∧ rhoT x < y} : ℚ)) (cnt_rhoT_half n Uc)
    (fun y hy => (cnt_rhoT_le n Uc y).trans (cntU_eps H.hn0 H.hZU H.haU hy)) s

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
/-- **`T` quantiles of `mdlB` are valid for `ρ̃`.** -/
theorem mdlB_qvalidV_T {c : Box.Ctx} {n : ℕ} (H : ZValidAt c n) :
    QValidV (tts n) ((n : ℚ) / 6) (mdlB c).QT rhoT := by
  have eT : ∀ s, (mdlB c).QT s = Qr c.aT 1 s (9 / 10) Box.VALS 0 := fun s => Qm_eq_Qr _ _ _
  rw [tts_eq]
  refine qvalidV_of_count Tc (mdlB c).QT rhoT (fun x y h => rhoT_mono h) (fun s => ?_)
  rw [eT]
  exact Qr_valid' vals_shape H.hq H.haT0 (by norm_num)
    (fun y => (#{x ∈ Icc 1 n | Tc x ∧ rhoT x < y} : ℚ)) (cnt_rhoT_half n Tc)
    (fun y hy => (cnt_rhoT_le n Tc y).trans (cntT_eps H.hn0 H.hZT H.haT hy)) s

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
/-- Mass form (units): `#{ρ̃ < y} ≤ q·F_U(y)`. -/
theorem mdlB_massV_U {c : Box.Ctx} {n : ℕ} (H : ZValidAt c n) (y : ℚ) :
    (#((uns n).filter fun v => rhoT v < y) : ℚ) ≤ (n / 6) * (mdlB c).FU y := by
  rw [uns_eq, filter_filter]
  show _ ≤ _ * Box.Fm c.aU 2 y
  unfold Box.Fm
  split_ifs with hy
  · have : {x ∈ Icc 1 n | Uc x ∧ rhoT x < y} ⊆ {x ∈ Icc 1 n | Uc x ∧ rhoT x < 1 / 2} :=
      fun x hx => by
        rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 hy⟩
    have h1 : (#{x ∈ Icc 1 n | Uc x ∧ rhoT x < y} : ℚ) ≤
        #{x ∈ Icc 1 n | Uc x ∧ rhoT x < 1 / 2} := by exact_mod_cast card_le_card this
    rw [cnt_rhoT_half n Uc] at h1; rw [mul_zero]; exact h1
  · exact (cnt_rhoT_le n Uc y).trans (cntU_eps H.hn0 H.hZU H.haU (lt_of_not_ge hy))

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
/-- Mass form (`T`): `#{ρ̃ < y} ≤ q·F_T(y)`. -/
theorem mdlB_massV_T {c : Box.Ctx} {n : ℕ} (H : ZValidAt c n) (y : ℚ) :
    (#((tts n).filter fun v => rhoT v < y) : ℚ) ≤ (n / 6) * (mdlB c).FT y := by
  rw [tts_eq, filter_filter]
  show _ ≤ _ * Box.Fm c.aT 1 y
  unfold Box.Fm
  split_ifs with hy
  · have : {x ∈ Icc 1 n | Tc x ∧ rhoT x < y} ⊆ {x ∈ Icc 1 n | Tc x ∧ rhoT x < 1 / 2} :=
      fun x hx => by
        rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 hy⟩
    have h1 : (#{x ∈ Icc 1 n | Tc x ∧ rhoT x < y} : ℚ) ≤
        #{x ∈ Icc 1 n | Tc x ∧ rhoT x < 1 / 2} := by exact_mod_cast card_le_card this
    rw [cnt_rhoT_half n Tc] at h1; rw [mul_zero]; exact h1
  · exact (cnt_rhoT_le n Tc y).trans (cntT_eps H.hn0 H.hZT H.haT (lt_of_not_ge hy))

/-! ## The adaptive discard set -/

/-- Odd vertices of `A` with `ρ₅ < 1/2` and `Rcnt(ρ₅) ≤ D`. -/
def Xbad (n D : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun y => (IsT y ∨ IsU y) ∧ rho5 y < 1 / 2 ∧ Rcnt n (rho5 y) ≤ D)

lemma Xbad_sub (n D : ℕ) (A : Finset ℕ) : Xbad n D A ⊆ A := filter_subset _ _

theorem Xbad_card_le_D {n D : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : (Xbad n D A).card ≤ D := by
  classical
  rcases (Xbad n D A).eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  obtain ⟨y0, hy0, hmax⟩ := (Xbad n D A).exists_max_image rho5 hne
  have hy0' := (mem_filter.1 hy0).2
  have hsub : Xbad n D A ⊆ {x ∈ Icc 1 n | (IsT x ∨ IsU x) ∧ rho5 x ≤ rho5 y0} := by
    intro x hx
    have hx' := mem_filter.1 hx
    rw [mem_filter]
    exact ⟨hA hx'.1, hx'.2.1, hmax x hx⟩
  exact (card_le_card hsub).trans hy0'.2.2

theorem Xbad_card_le_R {n D : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (Xbad n D A).card ≤ Rcnt n (1 / 2) := by
  apply card_le_card
  intro x hx
  have hx' := mem_filter.1 hx
  rw [mem_filter]
  exact ⟨hA hx'.1, hx'.2.1, hx'.2.2.1.le⟩

theorem Xbad_card_le_cR {n D : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    ((Xbad n D A).card : ℚ) ≤ cR * n := by
  have h1 : ((Xbad n D A).card : ℚ) ≤ Rcnt n (1 / 2) := by exact_mod_cast Xbad_card_le_R hA
  have h2 := rcnt_bound n (s := 1 / 2) (by norm_num)
  have : (2 * (1 / 2 : ℚ)) ^ 69 = 1 := by norm_num
  rw [this, mul_one] at h2
  linarith

/-- Every discarded vertex is strictly below every kept odd vertex. -/
theorem Xbad_below {n D : ℕ} {A : Finset ℕ} {x y : ℕ} (hx : x ∈ Xbad n D A) (hyA : y ∈ A)
    (hy : y ∉ Xbad n D A) (hyo : IsT y ∨ IsU y) : rho5 x < rho5 y := by
  have hx' := (mem_filter.1 hx).2
  by_contra hle
  push Not at hle
  apply hy
  rw [Xbad, mem_filter]
  exact ⟨hyA, hyo, lt_of_le_of_lt hle hx'.2.1, (rcnt_mono n hle).trans hx'.2.2⟩

/-- Kept vertices satisfy the hypothesis of `tail_good`. -/
theorem kept_tail {n D : ℕ} {A : Finset ℕ} {y : ℕ} (hyA : y ∈ A) (hy : y ∉ Xbad n D A)
    (hyo : IsT y ∨ IsU y) (hlow : rho5 y < 1 / 2) : (D : ℚ) + 1 ≤ Rcnt n (rho5 y) := by
  have : D + 1 ≤ Rcnt n (rho5 y) := by
    by_contra h
    apply hy
    rw [Xbad, mem_filter]
    exact ⟨hyA, hyo, hlow, by omega⟩
  exact_mod_cast this

/-! ## Rank offset: windows of the kept set stay anchored -/

/-- If `X ⊆ V` is disjoint from `S ⊆ V` and lies strictly below `y ∈ S` in key, the rank of `y` in
`V` is at least its rank in `S` plus `|X|`. -/
theorem rk_offset {S V X : Finset ℕ} (hSV : S ⊆ V) (hXV : X ⊆ V) (hdis : Disjoint S X) {y : ℕ}
    (hbelow : ∀ x ∈ X, key x ≤ key y) : rkρ S y + X.card ≤ rkρ V y := by
  rw [rkρ_eq, rkρ_eq]
  have hd : Disjoint (S.filter fun z => key z ≤ key y) X :=
    disjoint_of_subset_left (filter_subset _ _) hdis
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro z hz
  rcases mem_union.1 hz with hz | hz
  · rw [mem_filter] at hz ⊢; exact ⟨hSV hz.1, hz.2⟩
  · rw [mem_filter]; exact ⟨hXV hz, hbelow z hz⟩

/-! ## Defect partners with `ρ₅ ≥ x ≥ 1/2` from `ρ̃`-masses -/

lemma cnt_rho5_lt_le (V : Finset ℕ) {x : ℚ} (hx : 1 / 2 ≤ x) :
    (#(V.filter fun v => rho5 v < x) : ℚ) ≤
      #(V.filter fun v => rhoT v < x) + #(V.filter fun v => rho5 v < 1 / 2) := by
  have : V.filter (fun v => rho5 v < x) ⊆
      V.filter (fun v => rhoT v < x) ∪ V.filter (fun v => rho5 v < 1 / 2) := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : rho5 v < 1 / 2
    · exact Or.inr ⟨hv.1, h⟩
    · push Not at h
      exact Or.inl ⟨hv.1, by rw [rhoT_eq h]; exact hv.2⟩
  have h := (card_le_card this).trans (card_union_le _ _)
  exact_mod_cast h

theorem tu_partner_Z {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs x FT rh THR Zc : ℚ} (hu0 : u ≠ 0)
    (hu : Nat.Coprime u 6) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W) (hx : 1 / 2 ≤ x)
    (hF : (#((tts n).filter fun τ => rhoT τ < x) : ℚ) ≤ (n / 6) * FT)
    (hZ : (#((tts n).filter fun τ => rho5 τ < 1 / 2) : ℚ) ≤ Zc)
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (hsur : THR < rs - FT - rh)
    (hTHR : 2 ^ W / 2 + Zc ≤ THR * (n / 6)) (hn : 0 < n) :
    ∃ τ ∈ A, IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ := by
  have hq : (0 : ℚ) < n / 6 := by positivity
  refine tu_partner_exists (FT := FT + Zc / (n / 6)) (THR := THR - Zc / (n / 6)) hu0 hu hrs hW
    ?_ hr (by linarith) ?_ hn
  · have h := cnt_rho5_lt_le (tts n) hx
    rw [mul_add, mul_div_cancel₀ _ hq.ne']
    linarith
  · rw [sub_mul, div_mul_cancel₀ _ hq.ne']; linarith

theorem uu_partner_Z {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs y FU kl THR Zc : ℚ}
    (hA : A ⊆ Icc 1 n) (hu0 : u ≠ 0) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W) (hy : 1 / 2 ≤ y)
    (hF : (#((uns n).filter fun v => rhoT v < y) : ℚ) ≤ (n / 6) * FU)
    (hZ : (#((uns n).filter fun v => rho5 v < 1 / 2) : ℚ) ≤ Zc)
    (hk : kl * (n / 6) ≤ (kA A : ℚ)) (hsur : THR < kl - FU - 2 * (1 - rs))
    (hTHR : 2 / 3 * 2 ^ W + 5 / 3 + Zc ≤ THR * (n / 6)) (hn : 0 < n) :
    ∃ v ∈ A, IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v := by
  have hq : (0 : ℚ) < n / 6 := by positivity
  refine uu_partner_exists (FU := FU + Zc / (n / 6)) (THR := THR - Zc / (n / 6)) hA hu0 hrs hW
    ?_ hk (by linarith) ?_ hn
  · have h := cnt_rho5_lt_le (uns n) hy
    rw [mul_add, mul_div_cancel₀ _ hq.ne']
    linarith
  · rw [sub_mul, div_mul_cancel₀ _ hq.ne']; linarith

end Erdos883.AsymBoxG
