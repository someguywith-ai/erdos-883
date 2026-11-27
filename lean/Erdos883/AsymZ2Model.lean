import Erdos883.AsymZ2Omega
import Erdos883.AsymSoundTab
import Erdos883.LinkMid

/-!
# Theorem Z2 (G2), part 1: the capped values `ρ̃ = max(ρ₅, 1/2)` and a model valid for all `n ≥ P7`

For `n ≥ P7` vertices with `ρ₅ < 1/2` exist, and no `Mid.Model` with a useful `Q(0)` is valid
for `ρ₅` itself (G1).  Here the window values are the *capped* values `ρ̃(x) = max(ρ₅(x), 1/2)`
(manuscript: the certified values of `Z₂`-vertices are `1/2`); the real demands touching a
vertex with `ρ₅ < 1/2` are handled separately (tail list, `AsymZ2Tail`).

* `cntT_lt_all`, `cntU_lt_all` : `#{ρ₅ < y} ≤ q (a + m·Σ_{v<y} mass)` for **every** `n ≥ 1`,
  with the atom enlarged by `6ε` (`ε = RankinZ` constant) for `Z₁ ∪ Z₂`.
* `QValidV`, `qvalidV_of_count`, `win_H1V` : value-generic copies of LinkRank's rank form.
* `mdlZ` : G1's coarse table model with atoms `533 u + 6ε`, `400 u + 6ε`, `u = 6/P7`;
  `mdlZ_qvalid_T/U` : `QValidV` for `ρ̃` at every `n ≥ P7`.
-/

namespace Erdos883.AsymZ2

open Finset Erdos883.Sieve Erdos883.Asym Erdos883.Mid Erdos883.Link Erdos883.AsymSound Erdos883.Cn

/-- The capped value `ρ̃(x) = max(ρ₅(x), 1/2)`. -/
def rhoT (x : ℕ) : ℚ := max (rho5 x) (1 / 2)

lemma rho5_le_rhoT (x : ℕ) : rho5 x ≤ rhoT x := le_max_left _ _
lemma half_le_rhoT (x : ℕ) : 1 / 2 ≤ rhoT x := le_max_right _ _
lemma rhoT_le_one (x : ℕ) : rhoT x ≤ 1 := max_le (rho5_le_one x) (by norm_num)
lemma rhoT_eq {x : ℕ} (h : 1 / 2 ≤ rho5 x) : rhoT x = rho5 x := max_eq_left h
lemma rhoT_mono {x y : ℕ} (h : rho5 x ≤ rho5 y) : rhoT x ≤ rhoT y := max_le_max h le_rfl

/-- The `RankinZ` constant. -/
def epsZ : ℚ := 14828 / 10 ^ 10 + 49324 / 10 ^ 10

/-- The tail weight `u = 6/P7`. -/
def uwZ : ℚ := 6 / 37182145

lemma sig_lt_of_notZ {x : ℕ} (hx0 : x ≠ 0) (hZ : ¬ Zexc x) {y : ℚ} (h : rho5 x < y) :
    rhoS (sig x) < 10 / 9 * y := by
  have h1 := rho5_eq_mul x hx0
  have h2 : 9 / 10 ≤ hTail x := by unfold Zexc at hZ; push Not at hZ; exact hZ.2
  have h3 := rhoS_nonneg (sig x)
  have : 9 / 10 * rhoS (sig x) ≤ rho5 x := by rw [h1]; nlinarith
  linarith

lemma cnt_split (n : ℕ) (P : ℕ → Prop) [DecidablePred P] {y t : ℚ}
    (ht : thrFam t = P31.powerset.filter (fun S => rhoS S < 10 / 9 * y)) :
    (#{x ∈ Icc 1 n | P x ∧ rho5 x < y} : ℚ) ≤
      #{x ∈ Icc 1 n | P x ∧ Zexc x} + (cntF n P (thrFam t) : ℚ) := by
  unfold cntF
  have : {x ∈ Icc 1 n | P x ∧ rho5 x < y} ⊆
      {x ∈ Icc 1 n | P x ∧ Zexc x} ∪ {x ∈ Icc 1 n | P x ∧ sig x ∈ thrFam t} := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_filter]
    by_cases hZ : Zexc x
    · exact Or.inl ⟨hx.1, hx.2.1, hZ⟩
    · refine Or.inr ⟨hx.1, hx.2.1, ?_⟩
      have hx0 : x ≠ 0 := by have := (mem_Icc.1 hx.1).1; omega
      rw [ht, mem_filter, mem_powerset]
      exact ⟨sig_subset x, sig_lt_of_notZ hx0 hZ hx.2.2⟩
  have h := (card_le_card this).trans (card_union_le _ _)
  exact_mod_cast h

/-- `T`, every `n`: `#{ρ₅ < y} ≤ (n/6)(aT + Σ_{v<y} m)` for `y > 1/2`, `aT ≥ 400·6/n + 6ε`. -/
theorem cntT_lt_all {VL : List (ℚ × ℚ)} {ix : List ℕ} {SP : List (ℚ × ℚ)}
    (hchk : tabChk VL ix SP = true) (hSP : SP = Box.sigPairs) {n : ℕ} (hn0 : 0 < n) {aT : ℚ}
    (haT : 400 * (6 / (n : ℚ)) + 6 * epsZ ≤ aT) {y : ℚ} (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aT + 1 * gsum VL y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_split n Tc ht
  have hZ : (#{x ∈ Icc 1 n | Tc x ∧ Zexc x} : ℚ) ≤ epsZ * n := (rankinZ_proved n).2
  have h2 := crt_T_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  have h3 := tabChk_dom hchk hSP y
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (400 : ℚ) + epsZ * n ≤ (n : ℚ) / 6 * aT := by
    have := mul_le_mul_of_nonneg_left haT (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (400 * (6 / n) + 6 * epsZ) = 400 + epsZ * n by field_simp] at this
    exact this
  have h5 : (n : ℚ) / 6 * gsum Box.sigPairs y ≤ (n : ℚ) / 6 * gsum VL y :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- Units, every `n`: `#{ρ₅ < y} ≤ (n/6)(aU + 2Σ_{v<y} m)`, `aU ≥ 533·6/n + 6ε`. -/
theorem cntU_lt_all {VL : List (ℚ × ℚ)} {ix : List ℕ} {SP : List (ℚ × ℚ)}
    (hchk : tabChk VL ix SP = true) (hSP : SP = Box.sigPairs) {n : ℕ} (hn0 : 0 < n) {aU : ℚ}
    (haU : 533 * (6 / (n : ℚ)) + 6 * epsZ ≤ aU) {y : ℚ} (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aU + 2 * gsum VL y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_split n Uc ht
  have hZ : (#{x ∈ Icc 1 n | Uc x ∧ Zexc x} : ℚ) ≤ epsZ * n := (rankinZ_proved n).1
  have h2 := crt_units_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  have h3 := tabChk_dom hchk hSP y
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (533 : ℚ) + epsZ * n ≤ (n : ℚ) / 6 * aU := by
    have := mul_le_mul_of_nonneg_left haU (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (533 * (6 / n) + 6 * epsZ) = 533 + epsZ * n by field_simp] at this
    exact this
  have h5 : (n : ℚ) / 3 * gsum Box.sigPairs y ≤ (n : ℚ) / 3 * gsum VL y :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-! ## Value-generic rank validity -/

/-- Every vertex of `V` of rank `≥ s·q` has `val ≥ Q s`. -/
def QValidV (V : Finset ℕ) (q : ℚ) (Q : ℚ → ℚ) (val : ℕ → ℚ) : Prop :=
  ∀ x ∈ V, ∀ s : ℚ, s * q ≤ (rkρ V x : ℚ) → Q s ≤ val x

/-- Count form ⇒ rank form for a value function monotone along the key order. -/
theorem qvalidV_of_count {n : ℕ} (P : ℕ → Prop) [DecidablePred P] (Q : ℚ → ℚ) (val : ℕ → ℚ)
    (hval : ∀ x y, rho5 x ≤ rho5 y → val x ≤ val y)
    (h : ∀ s, (#{x ∈ Icc 1 n | P x ∧ val x < Q s} : ℚ) < max 1 (s * ((n : ℚ) / 6))) :
    QValidV {x ∈ Icc 1 n | P x} ((n : ℚ) / 6) Q val := by
  intro x hx s hs
  by_contra hlt
  push Not at hlt
  have hsub : ({x ∈ Icc 1 n | P x}).filter (fun y => key y ≤ key x) ⊆
      {y ∈ Icc 1 n | P y ∧ val y < Q s} := by
    intro y hy
    rw [mem_filter, mem_filter] at hy
    rw [mem_filter]
    exact ⟨hy.1.1, hy.1.2, lt_of_le_of_lt (hval _ _ (rho_le_of_key_le hy.2)) hlt⟩
  have h1 := card_le_card hsub
  rw [← rkρ_eq] at h1
  have hx1 : x ∈ {y ∈ Icc 1 n | P y ∧ val y < Q s} := by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2, hlt⟩
  have h2 : 1 ≤ #{y ∈ Icc 1 n | P y ∧ val y < Q s} := card_pos.2 ⟨x, hx1⟩
  have h1' : (rkρ {x ∈ Icc 1 n | P x} x : ℚ) ≤ #{y ∈ Icc 1 n | P y ∧ val y < Q s} := by
    exact_mod_cast h1
  have h2' : (1 : ℚ) ≤ #{y ∈ Icc 1 n | P y ∧ val y < Q s} := by exact_mod_cast h2
  have := h s
  rcases le_total 1 (s * ((n : ℚ) / 6)) with hm | hm
  · rw [max_eq_right hm] at this; linarith
  · rw [max_eq_left hm] at this; linarith

/-- `win_H1` for a value function. -/
theorem win_H1V {S V F : Finset ℕ} (hSV : S ⊆ V) {K : ℕ} (hK : K ≤ (S \ F).card)
    {q lo l : ℚ} {Q : ℚ → ℚ} {val : ℕ → ℚ} (hQ : QValidV V q Q val) (hq : 0 < q)
    (hpos : (lo + l) * q ≤ (S.card : ℚ) - F.card) (r : ℕ) (hr : r < K) :
    Q (lo + (l - ((K - 1 - r : ℕ) : ℚ) / q)) ≤
      val ((win (S \ F) K)[r]'(by rw [length_win _ hK]; exact hr)) := by
  have hlen : r < (win (S \ F) K).length := by rw [length_win _ hK]; exact hr
  have hrk := win_rank_forced hSV hK r hlen
  refine hQ _ (sdiff_subset.trans hSV (win_getElem_mem r hlen)) _ ?_
  have e : (((K - 1 - r : ℕ) : ℚ)) = (K : ℚ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [e, add_mul, sub_mul, div_mul_cancel₀ _ hq.ne']
  linarith

/-- The capped window values. -/
noncomputable def zwinT (S : Finset ℕ) (K : ℕ) (r : ℕ) : ℚ := rhoT ((win S K).getD r 0)

lemma zwinT_eq {S : Finset ℕ} {K : ℕ} (r : ℕ) (hr : r < (win S K).length) :
    zwinT S K r = rhoT ((win S K)[r]) := by
  unfold zwinT; rw [List.getD_eq_getElem _ _ hr]

theorem zwinT_H1 {S V F : Finset ℕ} (hSV : S ⊆ V) {K : ℕ} (hK : K ≤ (S \ F).card)
    {q lo l : ℚ} {Q : ℚ → ℚ} (hQ : QValidV V q Q rhoT) (hq : 0 < q)
    (hpos : (lo + l) * q ≤ (S.card : ℚ) - F.card) :
    ∀ r < K, (fun s => Q (lo + s)) (l - ((K - 1 - r : ℕ) : ℚ) / q) ≤ zwinT (S \ F) K r := by
  intro r hr
  rw [zwinT_eq r (by rw [length_win _ hK]; exact hr)]
  exact win_H1V hSV hK hQ hq hpos r hr

/-! ## The tail model -/

/-- G1's coarse table model with the tail atoms. -/
def mdlZ : Model := tabModel VLc (533 * uwZ + 6 * epsZ) (400 * uwZ + 6 * epsZ)

lemma mdlZ_QT_mono : Monotone mdlZ.QT := by
  obtain ⟨m0, r, hVL, hS, hall⟩ := shape_spec vlc_shape
  exact fun s s' hss => Qr_mono hS (fun p hp => (hall p hp).2.1) 0 s s' hss

lemma mdlZ_QU_mono : Monotone mdlZ.QU := by
  obtain ⟨m0, r, hVL, hS, hall⟩ := shape_spec vlc_shape
  exact fun s s' hss => Qr_mono hS (fun p hp => (hall p hp).2.1) 0 s s' hss

lemma mdlZ_QT_nonneg (s : ℚ) : 0 ≤ mdlZ.QT s := by
  obtain ⟨m0, r, hVL, hS, hall⟩ := shape_spec vlc_shape
  exact Qr_nonneg (by norm_num) (fun p hp => (hall p hp).1) 0

lemma mdlZ_QU_nonneg (s : ℚ) : 0 ≤ mdlZ.QU s := by
  obtain ⟨m0, r, hVL, hS, hall⟩ := shape_spec vlc_shape
  exact Qr_nonneg (by norm_num) (fun p hp => (hall p hp).1) 0

lemma cnt_rhoT_half (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (#{x ∈ Icc 1 n | P x ∧ rhoT x < 1 / 2} : ℚ) = 0 := by
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro x _ h
  exact absurd h.2 (not_lt.2 (half_le_rhoT x))

lemma cnt_rhoT_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (y : ℚ) :
    (#{x ∈ Icc 1 n | P x ∧ rhoT x < y} : ℚ) ≤ #{x ∈ Icc 1 n | P x ∧ rho5 x < y} := by
  exact_mod_cast card_le_card (fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, lt_of_le_of_lt (rho5_le_rhoT x) hx.2.2⟩)

lemma uwZ_ge {n : ℕ} (hn : 37182145 ≤ n) : 6 / (n : ℚ) ≤ uwZ := by
  unfold uwZ
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  exact_mod_cast hn

/-- **`T`-quantiles of `mdlZ` are valid for `ρ̃` at every `n ≥ P7`.** -/
theorem mdlZ_qvalid_T {n : ℕ} (hn : 37182145 ≤ n) :
    QValidV (tts n) ((n : ℚ) / 6) mdlZ.QT rhoT := by
  have hn0 : 0 < n := by omega
  have hq : (0 : ℚ) < n / 6 := by positivity
  have haT : 400 * (6 / (n : ℚ)) + 6 * epsZ ≤ 400 * uwZ + 6 * epsZ := by
    have := uwZ_ge hn; linarith
  rw [tts_eq]
  refine qvalidV_of_count Tc mdlZ.QT rhoT (fun x y h => rhoT_mono h) (fun s => ?_)
  exact Qr_valid vlc_shape hq (by unfold uwZ epsZ; norm_num) (by norm_num)
    (fun y => (#{x ∈ Icc 1 n | Tc x ∧ rhoT x < y} : ℚ)) (cnt_rhoT_half n Tc)
    (fun y hy => (cnt_rhoT_le n Tc y).trans (cntT_lt_all vlc_tab sp_eq hn0 haT hy)) s

/-- **Unit quantiles of `mdlZ` are valid for `ρ̃` at every `n ≥ P7`.** -/
theorem mdlZ_qvalid_U {n : ℕ} (hn : 37182145 ≤ n) :
    QValidV (uns n) ((n : ℚ) / 6) mdlZ.QU rhoT := by
  have hn0 : 0 < n := by omega
  have hq : (0 : ℚ) < n / 6 := by positivity
  have haU : 533 * (6 / (n : ℚ)) + 6 * epsZ ≤ 533 * uwZ + 6 * epsZ := by
    have := uwZ_ge hn; linarith
  rw [uns_eq]
  refine qvalidV_of_count Uc mdlZ.QU rhoT (fun x y h => rhoT_mono h) (fun s => ?_)
  exact Qr_valid vlc_shape hq (by unfold uwZ epsZ; norm_num) (by norm_num)
    (fun y => (#{x ∈ Icc 1 n | Uc x ∧ rhoT x < y} : ℚ)) (cnt_rhoT_half n Uc)
    (fun y hy => (cnt_rhoT_le n Uc y).trans (cntU_lt_all vlc_tab sp_eq hn0 haU hy)) s

end Erdos883.AsymZ2
