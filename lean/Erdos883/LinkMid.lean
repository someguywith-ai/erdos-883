import Erdos883.LinkList
import Erdos883.MidSpec

/-!
# Link (F3), part 6: adapter to F1's mid-range interface (`MidSpec`)

* `qvalid_U`, `qvalid_T` : F1's `ModelValid` (count form of M1's Lemma `lem:valid`(a)) implies the
  rank form `QValid` used by `LinkRank` (every vertex of key-rank `≥ s q` has `ρ ≥ Q(s)`).
* `mass_U`, `mass_T` : `ModelValid` (b) in the filter form used by `LinkDefect`.
* `omega_of_iv`, `pow_omega_le_e` : `IvConstsOK` gives `ω₅(a) ≤ W` and `2^{ω₅(ab)} ≤ e` at every
  `n ≤ N₂`.
* `realLBe`, `demand_lb_e`, `TUStrategy.demand_lb_e`, `UUStrategy.demand_lb_e` : the real Hall
  list with the interval's `e` (instead of `2^W`).
* `box_facts` : for an instance in grid box `(ia,ib,ic)` with `n ∈ I` (non-boundary), the real
  parameters satisfy every inequality the model of `boxBp I ia ib ic = (kl, rh, dE, dS, muh, ·, ·)`
  assumes: `kl q ≤ k`, `r ≤ rh q` (with `rh` capped at `min(rh, kh, 1)`), `D_E ≤ d q`,
  `D ≤ (dE + dS) q`, `m ≤ muh q`, `|T_A| ≥ (1 - rh) q - 1/3`, `k ≤ kh q` (M1–M5).
* `partner_TU`, `partner_UU` : Prop 9.2 with `THR = I.THR` (`thrc = 34`, `W = 4`).
-/

namespace Erdos883.Link

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid

/-! ## Model validity → rank form -/

lemma uns_eq (n : ℕ) : uns n = {x ∈ Icc 1 n | Uc x} := rfl
lemma tts_eq (n : ℕ) : tts n = {x ∈ Icc 1 n | Tc x} := rfl

/-- Count form ⇒ rank form, for any class `V = {x ∈ [1,n] | P x}`. -/
theorem qvalid_of_count {n : ℕ} (P : ℕ → Prop) [DecidablePred P] (Q : ℚ → ℚ)
    (h : ∀ s, (#{x ∈ Icc 1 n | P x ∧ rho5 x < Q s} : ℚ) < max 1 (s * ((n : ℚ) / 6))) :
    QValid {x ∈ Icc 1 n | P x} ((n : ℚ) / 6) Q := by
  intro x hx s hs
  by_contra hlt
  push Not at hlt
  have hsub : ({x ∈ Icc 1 n | P x}).filter (fun y => key y ≤ key x) ⊆
      {y ∈ Icc 1 n | P y ∧ rho5 y < Q s} := by
    intro y hy
    rw [mem_filter, mem_filter] at hy
    rw [mem_filter]
    exact ⟨hy.1.1, hy.1.2, lt_of_le_of_lt (rho_le_of_key_le hy.2) hlt⟩
  have h1 := card_le_card hsub
  rw [← rkρ_eq] at h1
  have hx1 : x ∈ {y ∈ Icc 1 n | P y ∧ rho5 y < Q s} := by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2, hlt⟩
  have h2 : 1 ≤ #{y ∈ Icc 1 n | P y ∧ rho5 y < Q s} := card_pos.2 ⟨x, hx1⟩
  have h1' : (rkρ {x ∈ Icc 1 n | P x} x : ℚ) ≤ #{y ∈ Icc 1 n | P y ∧ rho5 y < Q s} := by
    exact_mod_cast h1
  have h2' : (1 : ℚ) ≤ #{y ∈ Icc 1 n | P y ∧ rho5 y < Q s} := by exact_mod_cast h2
  have := h s
  rcases le_total 1 (s * ((n : ℚ) / 6)) with hm | hm
  · rw [max_eq_right hm] at this; linarith
  · rw [max_eq_left hm] at this; linarith

theorem qvalid_U {I : Iv} {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) :
    QValid (uns n) ((n : ℚ) / 6) mdl.QU :=
  qvalid_of_count Uc mdl.QU ((hV.2.2.2.2 n hn).1)

theorem qvalid_T {I : Iv} {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) :
    QValid (tts n) ((n : ℚ) / 6) mdl.QT :=
  qvalid_of_count Tc mdl.QT ((hV.2.2.2.2 n hn).2.1)

theorem mass_U {I : Iv} {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) (y : ℚ) :
    (#((uns n).filter fun v => rho5 v < y) : ℚ) ≤ (n / 6) * mdl.FU y := by
  have := (hV.2.2.2.2 n hn).2.2.1 y
  rw [uns_eq, filter_filter]; exact this

theorem mass_T {I : Iv} {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) (y : ℚ) :
    (#((tts n).filter fun v => rho5 v < y) : ℚ) ≤ (n / 6) * mdl.FT y := by
  have := (hV.2.2.2.2 n hn).2.2.2 y
  rw [tts_eq, filter_filter]; exact this

/-! ## Interval constants -/

theorem omega_of_iv {I : Iv} (hC : IvConstsOK I) {n : ℕ} (hn : InIv I n) {a : ℕ} (ha : a ≠ 0)
    (han : a ≤ n) : omega5 a ≤ I.W := hC.2 a ha (han.trans hn.2)

theorem pow_omega_le_e {I : Iv} (hC : IvConstsOK I) {n : ℕ} (hn : InIv I n) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (han : a ≤ n) (hbn : b ≤ n) :
    (2 : ℚ) ^ omega5 (a * b) ≤ I.e := by
  exact_mod_cast hC.1 a b ha hb (han.trans hn.2) (hbn.trans hn.2)

/-! ## The real Hall list with the interval's `e` -/

/-- The real ρ-only lower bound of demand `d`, with inclusion–exclusion error `e`. -/
def realLBe (n : ℕ) (e δ dE dS rh t s : ℚ) (b : ℕ → ℕ) (tE d : ℕ) : ℚ :=
  if d < tE then (n / 6 : ℚ) * connLB (min δ 2) (rho5 (b d) * rho5 (b (d + 1))) - e
  else (n / 6 : ℚ) * linkLB dE dS rh t (rho5 (b d) * rho5 (b (d + 1))) - e - s

/-- `realLBe ≤ realLB` at `W = ω₅(b_d b_{d+1})` when `2^{ω₅} ≤ e`. -/
lemma realLBe_le {n : ℕ} {e δ dE dS rh t s : ℚ} {b : ℕ → ℕ} {tE d : ℕ}
    (he : (2 : ℚ) ^ omega5 (b d * b (d + 1)) ≤ e) :
    realLBe n e δ dE dS rh t s b tE d ≤
      realLB n (omega5 (b d * b (d + 1))) δ dE dS rh t s b tE d := by
  unfold realLBe realLB
  split_ifs <;> linarith

/-- Generic socket sequence, interval error `e` (`IvConstsOK`). -/
theorem demand_lb_e {I : Iv} (hC : IvConstsOK I) {n : ℕ} (hn : InIv I n) {A : Finset ℕ}
    {δ dE dS rh t s : ℚ} (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (hDE : (#(ens n \ A) : ℚ) ≤ δ * (n / 6)) (hD : (Dd n A : ℚ) ≤ (dE + dS) * (n / 6))
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (hblk : (#blk : ℚ) ≤ t * (n / 6) + s) (hs : 0 ≤ s)
    (d : ℕ) (hbA : b d ∈ A ∧ b (d + 1) ∈ A)
    (hodd : (IsT (b d) ∨ IsU (b d)) ∧ (IsT (b (d + 1)) ∨ IsU (b (d + 1))))
    (hU : tE ≤ d → IsU (b d) ∧ IsU (b (d + 1))) :
    realLBe n I.e δ dE dS rh t s b tE d ≤ #(demand A b tE blk d) := by
  obtain ⟨ha0, han⟩ := pos_of_mem hA hbA.1
  obtain ⟨hb0, hbn⟩ := pos_of_mem hA hbA.2
  have he := pow_omega_le_e hC hn ha0 hb0 han hbn
  refine le_trans (realLBe_le he) ?_
  -- apply the `W`-version with `OmegaPair` replaced by the single pair
  have hω : omega5 (b d * b (d + 1)) ≤ omega5 (b d * b (d + 1)) := le_rfl
  have hra : 0 ≤ rho5 (b d) ∧ rho5 (b d) ≤ rho5 (b d) := ⟨rho5_nonneg _, le_rfl⟩
  have hrb : 0 ≤ rho5 (b (d + 1)) ∧ rho5 (b (d + 1)) ≤ rho5 (b (d + 1)) :=
    ⟨rho5_nonneg _, le_rfl⟩
  unfold realLB demand
  by_cases hd : d < tE
  · rw [ite_eq_left hd]
    have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsE x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_left hd]
    rw [e]
    exact conn_box ha0 hb0 (coprime2_of_odd hodd.1) (coprime2_of_odd hodd.2) hra hrb hω hDE
  · rw [ite_eq_right hd]
    have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsLink blk x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_right hd]
    rw [e]
    obtain ⟨hu1, hu2⟩ := hU (not_lt.1 hd)
    exact link_box blk ha0 hb0 (coprime6_of_U hu1) (coprime6_of_U hu2) hra hrb hω hD hr hblk hs

/-- `OmegaPair n W` gives the generic pair bound with `e = 2^W`. -/
lemma pow_le_of_omegaPair {n W : ℕ} (hW : OmegaPair n W) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (han : a ≤ n) (hbn : b ≤ n) : (2 : ℚ) ^ omega5 (a * b) ≤ 2 ^ W :=
  pow_le_pow_right₀ (by norm_num) (hW a b ha hb han hbn)

/-! ## Box facts (M1–M5) for F1's grid boxes -/

/-- **M1–M5 for a mid-range grid box.** `boxBp I ia ib ic = (kl, rh, dE, dS, muh, jlo, jhi)` with
`d = kh - rl`. -/
theorem box_facts {I : Iv} {n : ℕ} (hn : InIv I n) (hN1 : 0 < I.N1) {A : Finset ℕ} {m ia ib ic : ℕ}
    (hI : Inst n A m) (hr6 : 6 * Rr n A ≤ n) (hB : InBox n A m ia ib ic) (hia : ia ≤ 39) :
    let kh : ℚ := if (ia : ℚ) / 20 + H < 2 then (ia : ℚ) / 20 + H else 2 + I.u1
    let bp := boxBp I ia ib ic
    bp.1 * (n / 6) ≤ (kA A : ℚ) ∧ (kA A : ℚ) ≤ kh * (n / 6) ∧
    (Rr n A : ℚ) ≤ bp.2.1 * (n / 6) ∧
    (#(ens n \ A) : ℚ) ≤ (kh - (ib : ℚ) / 20) * (n / 6) ∧
    (Dd n A : ℚ) ≤ (bp.2.2.1 + bp.2.2.2.1) * (n / 6) ∧
    bp.2.2.1 = min (kh - (ib : ℚ) / 20) 2 ∧
    (m : ℚ) ≤ bp.2.2.2.2.1 * (n / 6) ∧
    (1 - bp.2.1) * (n / 6) - 1 / 3 ≤ ((tts n ∩ A).card : ℚ) := by
  intro kh bp
  obtain ⟨hA, hc, hm2, hmn⟩ := hI
  obtain ⟨hR, hic⟩ := boxReal_of_inBox hB
  have hq : (0 : ℚ) ≤ n / 6 := by positivity
  have hnN : I.N1 ≤ n := hn.1
  -- `kh ≥ (ia+1)/20`
  have hkh : ((ia : ℚ) + 1) / 20 ≤ kh := by
    show ((ia : ℚ) + 1) / 20 ≤ (if (ia : ℚ) / 20 + H < 2 then (ia : ℚ) / 20 + H else 2 + I.u1)
    unfold H
    split_ifs with h
    · linarith
    · have : (0 : ℚ) ≤ I.u1 := by unfold Iv.u1; positivity
      have : (ia : ℚ) ≤ 39 := by exact_mod_cast hia
      linarith
  obtain ⟨hk1, hk2, hr1, hr2, hmu⟩ := hR
  have hk2' : (kA A : ℚ) ≤ kh * (n / 6) := le_trans hk2 (by nlinarith)
  have hR' : BoxReal n A m ((ia : ℚ) / 20) kh ((ib : ℚ) / 20) (((ib : ℚ) + 1) / 20)
      (((ic : ℚ) + 1) / 20) := ⟨hk1, hk2', hr1, hr2, hmu⟩
  have hDle := D_le hA hc hR'
  have hDE := DE_le hA hc hR'
  -- `r < k`
  have hDdeq := Dd_eq hA hc
  have hrk : (Rr n A : ℚ) + 1 ≤ kA A := by
    have : ((Dd n A + Rr n A + 1 : ℕ) : ℚ) = (kA A : ℚ) := by exact_mod_cast hDdeq
    push_cast at this
    have : (0 : ℚ) ≤ Dd n A := by positivity
    linarith
  have hr1q : (Rr n A : ℚ) ≤ 1 * (n / 6) := by
    have : ((6 * Rr n A : ℕ) : ℚ) ≤ n := by exact_mod_cast hr6
    push_cast at this; linarith
  -- unfold `bp`
  have hbp : bp = boxparGen ((ia : ℚ) / 20) kh ((ib : ℚ) / 20) ((ib : ℚ) / 20 + H)
      ((ic : ℚ) / 20 + H) := rfl
  have hH : (H : ℚ) = 1 / 20 := rfl
  rw [hbp]
  unfold boxparGen
  simp only
  refine ⟨hk1, hk2', ?_, hDE, ?_, by trivial, ?_, ?_⟩
  · -- `r ≤ min (min rh kh) 1 · q`
    have h1 : (Rr n A : ℚ) ≤ ((ib : ℚ) / 20 + H) * (n / 6) := by rw [hH]; linarith
    have h2 : (Rr n A : ℚ) ≤ kh * (n / 6) := by linarith
    rw [min_mul_of_nonneg _ _ hq, min_mul_of_nonneg _ _ hq]
    exact le_min (le_min h1 h2) hr1q
  · exact D_le_dEdS (by linarith)
  · rw [hH]; linarith
  · -- `|T_A| ≥ (1 - rh') q - 1/3` with the capped `rh'`
    have h := card_TA n A
    have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
    push_cast at this
    have hT := card_T_ge n
    have h1 : (Rr n A : ℚ) ≤ ((ib : ℚ) / 20 + H) * (n / 6) := by rw [hH]; linarith
    have h2 : (Rr n A : ℚ) ≤ kh * (n / 6) := by linarith
    have hmin : (Rr n A : ℚ) ≤ min (min ((ib : ℚ) / 20 + H) kh) 1 * (n / 6) := by
      rw [min_mul_of_nonneg _ _ hq, min_mul_of_nonneg _ _ hq]
      exact le_min (le_min h1 h2) hr1q
    nlinarith

/-! ## Defect partners with the interval's `THR` -/

lemma thr_iv {I : Iv} (hW : I.W ≤ 5) (hN1 : 0 < I.N1) {n : ℕ} (hn : InIv I n) :
    2 ^ I.W / 2 ≤ I.THR * (n / 6) ∧ 2 / 3 * 2 ^ I.W + 5 / 3 ≤ I.THR * (n / 6) := by
  have h := thr34_ok (n := n) hN1 hn.1 hW
  have : I.thrc = 34 := by
    unfold Iv.thrc; rw [max_eq_left (by omega)]; norm_num
  unfold Iv.THR Iv.u1; rw [this]; push_cast; exact h

/-- **TU partner** (Prop 9.2) with `THR = I.THR`: if `rs ≤ ρ(u*)` and the model surplus
`rs - F_T(x) - ρ_hi > THR`, some `τ ∈ T_A` coprime to `u*` has `ρ(τ) ≥ x`. -/
theorem partner_TU {I : Iv} (hC : IvConstsOK I) (hW5 : I.W ≤ 5) (hN1 : 0 < I.N1)
    {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) {A : Finset ℕ} {u : ℕ}
    (huA : u ∈ A) (hA : A ⊆ Icc 1 n) (hu : IsU u) {rs x rh : ℚ} (hrs : rs ≤ rho5 u)
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (hsur : I.THR < rs - mdl.FT x - rh) :
    ∃ τ ∈ A, IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ := by
  obtain ⟨hu0, hun⟩ := pos_of_mem hA huA
  have hn0 : 0 < n := by have := hn.1; omega
  exact tu_partner_exists hu0 (coprime6_of_U hu) hrs (omega_of_iv hC hn hu0 hun)
    (mass_T hV hn x) hr hsur (thr_iv hW5 hN1 hn).1 hn0

/-- **UU partner** (Prop 9.2) with `THR = I.THR`: if `rs ≤ ρ(u*)`, `kl q ≤ k` and the surplus
`kl - F_U(y) - 2(1 - rs) > THR`, some `u' ∈ U_A ∖ {u*}` coprime to `u*` has `ρ(u') ≥ y`. -/
theorem partner_UU {I : Iv} (hC : IvConstsOK I) (hW5 : I.W ≤ 5) (hN1 : 0 < I.N1)
    {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) {A : Finset ℕ} {u : ℕ}
    (huA : u ∈ A) (hA : A ⊆ Icc 1 n) {rs y kl : ℚ} (hrs : rs ≤ rho5 u)
    (hk : kl * (n / 6) ≤ (kA A : ℚ)) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - rs)) :
    ∃ v ∈ A, IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v := by
  obtain ⟨hu0, hun⟩ := pos_of_mem hA huA
  have hn0 : 0 < n := by have := hn.1; omega
  exact uu_partner_exists hA hu0 hrs (omega_of_iv hC hn hu0 hun) (mass_U hV hn y) hk hsur
    (thr_iv hW5 hN1 hn).2 hn0

end Erdos883.Link
