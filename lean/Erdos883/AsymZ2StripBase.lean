import Erdos883.AsymZ2SmallK
import Erdos883.MidSoundS5

/-!
# Theorem Z2 (G2), part 6: generic tools for the strip tail

* `demand_ge` : generic per-pair bound `2qρρ' - D - 2^{ω₅(pair)}` for any socket sequence.
* `demand_phiZ` : per-pair version of F5's `demand_phi` (`q·Λ - 2^{ω₅(pair)}`).
* `uu_sockets` : the sockets of a UU / UU0 strategy satisfy `Sockets`.
* `supplies_mono` : `Supplies A' m → Supplies A m` for `A' ⊆ A` (larger candidate sets).
* `goodList_of_baseZ` : F5's `goodList_of_base` with a tail list.
* `topEl_valueV`, `top_rho_half` : value of `u*` for `ρ̃`, and `ρ₅(u*) ≥ 1/2` when `k > cR n`.
* `partner_TUZ`, `partner_UUZ` : defect partners for `n ≥ P7` against `mdlZ`.
-/

namespace Erdos883.AsymZ2

open Finset Erdos883.Sieve Erdos883.Asym Erdos883.Assembly Erdos883.Link Erdos883.Cn
open Erdos883.Mid Erdos883.MidSound Erdos883.Cell Erdos883.AsymSound

/-! ## Per-pair demand bounds -/

/-- **Generic per-pair bound**: `2 q ρρ' - D - 2^{ω₅}` candidates. -/
theorem demand_ge {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hn : 0 < n)
    (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ) (d : ℕ) (hbA : b d ∈ A ∧ b (d + 1) ∈ A)
    (hodd : (IsT (b d) ∨ IsU (b d)) ∧ (IsT (b (d + 1)) ∨ IsU (b (d + 1))))
    (hU : tE ≤ d → IsU (b d) ∧ IsU (b (d + 1))) :
    2 * ((n : ℚ) / 6) * (rho5 (b d) * rho5 (b (d + 1))) - Dd n A
      - 2 ^ omega5 (b d * b (d + 1)) ≤ #(demand A b tE blk d) := by
  have hq : (0 : ℚ) < n / 6 := by positivity
  set dq : ℚ := (Dd n A : ℚ) / (n / 6) with hdq
  have hDdq : (Dd n A : ℚ) = dq * (n / 6) := by rw [hdq]; field_simp
  obtain ⟨ha0, han⟩ := pos_of_mem hA hbA.1
  obtain ⟨hb0, hbn⟩ := pos_of_mem hA hbA.2
  have hra : 0 ≤ rho5 (b d) ∧ rho5 (b d) ≤ rho5 (b d) := ⟨rho5_nonneg _, le_rfl⟩
  have hrb : 0 ≤ rho5 (b (d + 1)) ∧ rho5 (b (d + 1)) ≤ rho5 (b (d + 1)) :=
    ⟨rho5_nonneg _, le_rfl⟩
  have hP0 : 0 ≤ rho5 (b d) * rho5 (b (d + 1)) := mul_nonneg hra.1 hrb.1
  have hω : omega5 (b d * b (d + 1)) ≤ omega5 (b d * b (d + 1)) := le_rfl
  unfold demand
  by_cases hdt : d < tE
  · have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsE x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_left hdt]
    rw [e]
    have hDE : (#(ens n \ A) : ℚ) ≤ dq * (n / 6) := by
      rw [← hDdq]; exact_mod_cast card_ens_sdiff_le n A
    have h := conn_box ha0 hb0 (coprime2_of_odd hodd.1) (coprime2_of_odd hodd.2) hra hrb hω hDE
    unfold connLB at h
    have hmin : min dq 2 ≤ dq := min_le_left _ _
    have : (n / 6 : ℚ) * (2 * (rho5 (b d) * rho5 (b (d + 1))) - dq) ≤
        (n / 6 : ℚ) * (2 * (rho5 (b d) * rho5 (b (d + 1))) - min dq 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    rw [hDdq]
    linarith
  · have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsLink blk x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_right hdt]
    rw [e]
    obtain ⟨hu1, hu2⟩ := hU (not_lt.1 hdt)
    have hD : (Dd n A : ℚ) ≤ (dq + 0) * (n / 6) := by rw [add_zero, hDdq]
    have hr : (Rr n A : ℚ) ≤ ((Rr n A : ℚ) / (n / 6)) * (n / 6) := by
      rw [div_mul_cancel₀ _ hq.ne']
    have hblk : (#blk : ℚ) ≤ ((#blk : ℚ) / (n / 6)) * (n / 6) + 0 := by
      rw [div_mul_cancel₀ _ hq.ne', add_zero]
    have h := link_box blk ha0 hb0 (coprime6_of_U hu1) (coprime6_of_U hu2) hra hrb hω
      hD hr hblk le_rfl
    unfold linkLB at h
    have hm1 : 3 * (rho5 (b d) * rho5 (b (d + 1))) - dq - 0 ≤
        max 0 (3 * (rho5 (b d) * rho5 (b (d + 1))) - dq - 0) +
          max 0 (rho5 (b d) * rho5 (b (d + 1)) - (Rr n A : ℚ) / (n / 6) - (#blk : ℚ) / (n / 6)) :=
      le_trans (le_max_right _ _) (le_add_of_nonneg_right (le_max_left _ _))
    have := mul_le_mul_of_nonneg_left hm1 hq.le
    rw [hDdq]
    nlinarith

/-- **Per-pair `demand_phi`**: `q Λ - 2^{ω₅(pair)} ≤ #candidates`, `D ≤ d₀ q`, `d₀ ≤ 2`. -/
theorem demand_phiZ {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) {d0 : ℚ} (hd2 : d0 ≤ 2)
    (hq : (0 : ℚ) < n / 6) (hD : (Dd n A : ℚ) ≤ d0 * (n / 6))
    (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ) (d : ℕ) (hbA : b d ∈ A ∧ b (d + 1) ∈ A)
    (hodd : (IsT (b d) ∨ IsU (b d)) ∧ (IsT (b (d + 1)) ∨ IsU (b (d + 1))))
    (hU : tE ≤ d → IsU (b d) ∧ IsU (b (d + 1))) :
    (n / 6 : ℚ) * (if d < tE then phiT d0 (rho5 (b d)) (rho5 (b (d + 1)))
      else phiB d0 (rho5 (b d)) (rho5 (b (d + 1)))) - 2 ^ omega5 (b d * b (d + 1)) ≤
        #(demand A b tE blk d) := by
  have hDE : (#(ens n \ A) : ℚ) ≤ d0 * (n / 6) :=
    le_trans (by exact_mod_cast card_ens_sdiff_le n A) hD
  have hD' : (Dd n A : ℚ) ≤ (d0 + 0) * (n / 6) := by rw [add_zero]; exact hD
  have hr : (Rr n A : ℚ) ≤ ((Rr n A : ℚ) / (n / 6)) * (n / 6) := by
    rw [div_mul_cancel₀ _ hq.ne']
  have hblk : (#blk : ℚ) ≤ ((#blk : ℚ) / (n / 6)) * (n / 6) + 0 := by
    rw [div_mul_cancel₀ _ hq.ne', add_zero]
  obtain ⟨ha0, han⟩ := pos_of_mem hA hbA.1
  obtain ⟨hb0, hbn⟩ := pos_of_mem hA hbA.2
  have hra : 0 ≤ rho5 (b d) ∧ rho5 (b d) ≤ rho5 (b d) := ⟨rho5_nonneg _, le_rfl⟩
  have hrb : 0 ≤ rho5 (b (d + 1)) ∧ rho5 (b (d + 1)) ≤ rho5 (b (d + 1)) :=
    ⟨rho5_nonneg _, le_rfl⟩
  have hω : omega5 (b d * b (d + 1)) ≤ omega5 (b d * b (d + 1)) := le_rfl
  have ha := rho5_nonneg (b d)
  have hb := rho5_nonneg (b (d + 1))
  unfold demand
  by_cases hdt : d < tE
  · rw [if_pos hdt]
    have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsE x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_left hdt]
    rw [e]
    have h := conn_box ha0 hb0 (coprime2_of_odd hodd.1) (coprime2_of_odd hodd.2) hra hrb hω hDE
    unfold connLB at h
    rw [phiT_of_nonneg ha hb, min_eq_left hd2] at *
    linarith
  · rw [if_neg hdt]
    have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsLink blk x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_right hdt]
    rw [e]
    obtain ⟨hu1, hu2⟩ := hU (not_lt.1 hdt)
    have h := link_box blk ha0 hb0 (coprime6_of_U hu1) (coprime6_of_U hu2) hra hrb hω hD' hr hblk
      le_rfl
    unfold linkLB at h
    have e1 : phiB d0 (rho5 (b d)) (rho5 (b (d + 1))) ≤
        max 0 (3 * (rho5 (b d) * rho5 (b (d + 1))) - d0 - 0) +
        max 0 (rho5 (b d) * rho5 (b (d + 1)) - (Rr n A : ℚ) / (n / 6) - (#blk : ℚ) / (n / 6)) := by
      unfold phiB
      rw [max_eq_left ha, max_eq_left hb, sub_zero, max_comm]
      exact le_add_of_nonneg_right (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left e1 hq.le
    linarith

/-! ## Sockets of UU / UU0 -/

theorem uu_cls {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) :
    ∀ i ≤ m, bUU S.t S.u' S.τ S.w i ∈ A ∧
      (IsT (bUU S.t S.u' S.τ S.w i) ∨ IsU (bUU S.t S.u' S.τ S.w i)) ∧
      (uuE S.t ≤ i → i ≠ 0 → IsU (bUU S.t S.u' S.τ S.w i)) := by
  intro i hi
  have := S.hm
  have := S.hj
  unfold bUU
  by_cases h0 : i = 0
  · rw [ite_eq_left h0]
    exact ⟨S.hu'A, Or.inr S.hu'U, fun _ h => absurd h0 h⟩
  · rw [ite_eq_right h0]
    by_cases h : i ≤ S.t
    · rw [ite_eq_left h]
      refine ⟨S.hτA _ (by omega), Or.inl (S.hτT _ (by omega)), fun hE _ => ?_⟩
      unfold uuE at hE
      split_ifs at hE with ht0 <;> omega
    · rw [ite_eq_right h]
      exact ⟨S.hwA _ (by omega), Or.inr (S.hwU _ (by omega)), fun _ _ => S.hwU _ (by omega)⟩

theorem uu_inj {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) :
    ∀ i ≤ m, ∀ i' ≤ m, bUU S.t S.u' S.τ S.w i = bUU S.t S.u' S.τ S.w i' → i = i' := by
  have := S.hm
  have := S.hj
  have hc : ∀ i ≤ m, (i = 0 ∧ bUU S.t S.u' S.τ S.w i = S.u') ∨
      (1 ≤ i ∧ i ≤ S.t ∧ bUU S.t S.u' S.τ S.w i = S.τ (i - 1)) ∨
      (S.t < i ∧ bUU S.t S.u' S.τ S.w i = S.w (i - 1 - S.t)) := by
    intro i hi
    unfold bUU
    by_cases h0 : i = 0
    · left; exact ⟨h0, by rw [ite_eq_left h0]⟩
    · rw [ite_eq_right h0]
      by_cases h : i ≤ S.t
      · right; left; exact ⟨by omega, h, by rw [ite_eq_left h]⟩
      · right; right; exact ⟨by omega, by rw [ite_eq_right h]⟩
  intro i hi i' hi' heq
  rcases hc i hi with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, e1⟩ <;>
    rcases hc i' hi' with ⟨h1', e1'⟩ | ⟨h1', h2', e1'⟩ | ⟨h1', e1'⟩ <;>
    rw [e1, e1'] at heq
  · omega
  · exact absurd heq (fun h => T_ne_U (S.hτT _ (by omega)) S.hu'U h.symm)
  · exact absurd heq.symm (S.hu'w _ (by omega))
  · exact absurd heq (T_ne_U (S.hτT _ (by omega)) S.hu'U)
  · have := S.hτ _ (by omega) _ (by omega) heq; omega
  · exact absurd heq (T_ne_U (S.hτT _ (by omega)) (S.hwU _ (by omega)))
  · exact absurd heq (S.hu'w _ (by omega))
  · exact absurd heq.symm (T_ne_U (S.hτT _ (by omega)) (S.hwU _ (by omega)))
  · have := S.hw _ (by omega) _ (by omega) heq; omega

theorem uu_sockets {n : ℕ} {A : Finset ℕ} {m : ℕ} (hA : A ⊆ Icc 1 n) (S : UUStrategy A m) :
    Sockets n m (bUU S.t S.u' S.τ S.w) :=
  ⟨fun i hi => hA (uu_cls S i hi).1, fun i hi => (uu_cls S i hi).2.1, uu_inj S⟩

/-! ## Monotonicity of `Supplies` -/

/-- A UU strategy in `A' ⊆ A` is one in `A`. -/
def UUStrategy.mono {A' A : Finset ℕ} {m : ℕ} (h : A' ⊆ A) (S : UUStrategy A' m) :
    UUStrategy A m where
  t := S.t
  j := S.j
  u' := S.u'
  τ := S.τ
  w := S.w
  hj := S.hj
  hm := S.hm
  hτA := fun i hi => h (S.hτA i hi)
  hτT := S.hτT
  hτ := S.hτ
  hu'A := h S.hu'A
  hu'U := S.hu'U
  hwA := fun i hi => h (S.hwA i hi)
  hwU := S.hwU
  hw := S.hw
  hu'w := S.hu'w
  hdef := S.hdef

lemma demand_mono {A' A : Finset ℕ} (h : A' ⊆ A) (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ) (d : ℕ) :
    (demand A' b tE blk d).card ≤ (demand A b tE blk d).card := by
  unfold demand; exact card_le_card (filter_subset_filter _ h)

/-- **`Supplies` is monotone in `A`.** -/
theorem supplies_mono {A' A : Finset ℕ} {m : ℕ} (h : A' ⊆ A) (hS : Supplies A' m) :
    Supplies A m := by
  rcases hS with ⟨S, lam, hlam, hg⟩ | ⟨S, lam, hlam, hg⟩
  · refine Or.inl ⟨TUStrategy.mono h S, lam, fun d hd => (hlam d hd).trans ?_, hg⟩
    exact demand_mono h _ _ _ d
  · refine Or.inr ⟨UUStrategy.mono h S, lam, fun d hd => (hlam d hd).trans ?_, hg⟩
    exact demand_mono h _ _ _ d

/-! ## The final split with a tail -/

/-- F5's `goodList_of_base` with the tail list: the capped model list `Λ̃` is
`(σ + Δ)`-good from position `t₀` on; non-tail demands have `ℓ ≥ qΛ̃ - σ`; the first `t₀`
non-tail demands have `ℓ ≥ I0`; the tail is good with at most `Tm` members. -/
theorem goodList_of_baseZ {m t0 : ℕ} (ht0 : t0 ≤ m) {X : ℕ → Finset ℕ} {Λ ℓ : ℕ → ℚ}
    (Θ : ℕ → Prop) [DecidablePred Θ] {q σ Δ I0 : ℚ} {Tm : ℕ}
    (hℓ : ∀ d < m, ℓ d ≤ (X d).card)
    (hbase : DGood (σ + Δ)
      ((((List.range (m - t0)).map (fun i => Λ (t0 + i)) : List ℚ) : Multiset ℚ).map (q * ·)))
    (hnt : ∀ d < m, t0 ≤ d → ¬ Θ d → q * Λ d - σ ≤ ℓ d)
    (hins : ∀ d < t0, ¬ Θ d → I0 ≤ ℓ d)
    (hT1 : ∀ v : ℕ, ((range m).filter (fun d => Θ d ∧ ℓ d ≤ v)).card ≤ v)
    (hT2 : ((range m).filter (fun d => Θ d)).card ≤ Tm)
    (hSΔ : ((t0 + Tm : ℕ) : ℚ) ≤ Δ) (hSI : ((t0 + Tm : ℕ) : ℚ) ≤ I0) :
    GoodList m (fun d => (X d).card) := by
  classical
  have hΔ0 : (0 : ℚ) ≤ Δ := le_trans (Nat.cast_nonneg _) hSΔ
  have hg := hbase.map_sub (σ := σ) (by linarith)
  rw [Multiset.map_map, Multiset.map_coe, List.map_map,
    show σ + Δ - σ = Δ by ring] at hg
  refine goodList_of_split3 (ℓ := ℓ) (P := fun d => t0 ≤ d ∧ ¬ Θ d) (Θ := Θ) (Δ := Δ)
    (I0 := I0) (S := t0) (Tm := Tm) hℓ ?_ ?_ ?_ hT1 hT2 hSΔ hSI
  · intro v
    have hdich := dichotomy_of_dgood hg v
    have hle : ((range m).filter (fun d => (t0 ≤ d ∧ ¬ Θ d) ∧ ℓ d ≤ v)).card ≤
        ((range (m - t0)).filter (fun k => (((fun l => max 0 (l - σ)) ∘ fun x => q * x) ∘
          fun i => Λ (t0 + i)) k < (v : ℚ) + 1)).card := by
      apply card_le_card_of_injOn (fun d => d - t0)
      · intro d hd
        rw [coe_filter] at hd
        obtain ⟨hdm, ⟨hd1, hnt'⟩, hdv⟩ := hd
        rw [coe_filter]
        refine ⟨mem_range.2 (show d - t0 < m - t0 by rw [mem_range] at hdm; omega), ?_⟩
        simp only [Function.comp, show t0 + (d - t0) = d by omega]
        have := hnt d (mem_range.1 hdm) hd1 hnt'
        have : (0 : ℚ) ≤ v := Nat.cast_nonneg _
        rw [max_lt_iff]; constructor <;> linarith
      · intro d hd d' hd' h
        rw [coe_filter] at hd hd'
        obtain ⟨-, ⟨h1, -⟩, -⟩ := hd
        obtain ⟨-, ⟨h1', -⟩, -⟩ := hd'
        have h' : d - t0 = d' - t0 := h
        omega
    rcases hdich with h0 | hlt
    · left; exact Nat.le_zero.1 (hle.trans (le_of_eq h0))
    · right
      have h3 : (((range m).filter (fun d => (t0 ≤ d ∧ ¬ Θ d) ∧ ℓ d ≤ v)).card : ℚ) ≤
          ((range (m - t0)).filter (fun k => (((fun l => max 0 (l - σ)) ∘ fun x => q * x) ∘
          fun i => Λ (t0 + i)) k < (v : ℚ) + 1)).card := by exact_mod_cast hle
      linarith
  · intro d hd hnot hnt'
    have : ¬ t0 ≤ d := fun h => hnot ⟨h, hnt'⟩
    exact hins d (by omega) hnt'
  · have hsub : (range m).filter (fun d => ¬ (t0 ≤ d ∧ ¬ Θ d) ∧ ¬ Θ d) ⊆ range t0 := by
      intro d hd
      rw [mem_filter, mem_range] at hd
      rw [mem_range]
      by_contra h
      exact hd.2.1 ⟨by omega, hd.2.2⟩
    exact (card_le_card hsub).trans (by simp)

/-! ## `u*` and the defect partners for `n ≥ P7` -/

/-- `Q(κ_lo) ≤ ρ̃(u*)` from `QValidV`. -/
theorem topEl_valueV {S V : Finset ℕ} (hSV : S ⊆ V) (h : S.Nonempty) {q kl : ℚ}
    {Q : ℚ → ℚ} {val : ℕ → ℚ} (hQ : QValidV V q Q val) (hk : kl * q ≤ S.card) :
    Q kl ≤ val (topEl S h) :=
  hQ _ (hSV (topEl_mem S h)) kl (hk.trans (by exact_mod_cast topEl_rk hSV h))

/-- If `A` has more than `cR n` units, its top unit has `ρ₅ ≥ 1/2`. -/
theorem top_rho_half {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hne : (A.filter IsU).Nonempty)
    (hk : cR * n < (A.filter IsU).card) : 1 / 2 ≤ rho5 (topEl (A.filter IsU) hne) := by
  by_contra hlt
  push Not at hlt
  have hsub : A.filter IsU ⊆ {x ∈ Icc 1 n | Uc x ∧ rho5 x ≤ 1 / 2} := by
    intro x hx
    have hx' := mem_filter.1 hx
    rw [mem_filter]
    exact ⟨hA hx'.1, hx'.2, (rho_le_topEl hne hx).trans hlt.le⟩
  have h1 := card_le_card hsub
  have h2 := rankinHalf_le n Uc
  have : ((A.filter IsU).card : ℚ) ≤ 14828 / 10 ^ 10 * n :=
    le_trans (by exact_mod_cast h1) h2
  unfold cR at hk
  linarith

/-- The partner threshold: `514·u + 2·10⁻⁵` (`2^{ω(u)} ≤ √n/20`, plus the `Z₂` mass `6 cR`). -/
def thrZ : ℚ := 514 * uwZ + 1 / 50000

lemma thr_pow {n u : ℕ} (hn : 37182145 ≤ n) (hu0 : u ≠ 0) (hun : u ≤ n) :
    2 / 3 * (2 : ℚ) ^ omega5 u + 5 / 3 ≤ 514 * uwZ * (n / 6) ∧
      (2 : ℚ) ^ omega5 u / 2 ≤ 514 * uwZ * (n / 6) := by
  have h := two_pow_omega_sq hn hu0 hun
  have hr := rho5_le_one u
  have hr0 := rho5_nonneg u
  have hnq : (37182145 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (20 * (2 : ℚ) ^ omega5 u) ^ 2 ≤ n := by
    calc _ ≤ (n : ℚ) * rho5 u ^ 2 := h
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = n := mul_one _
  -- `20·2^ω ≤ √n ≤ n / 6097`, so `2^ω ≤ n / 121940`
  have h2 : (2 : ℚ) ^ omega5 u ≤ n / 121940 := by
    by_contra hc
    push Not at hc
    have : (n : ℚ) / 6097 < 20 * 2 ^ omega5 u := by linarith
    have h3 : ((n : ℚ) / 6097) ^ 2 < (20 * 2 ^ omega5 u) ^ 2 :=
      pow_lt_pow_left₀ this (by positivity) (by norm_num)
    have : (n : ℚ) ≤ ((n : ℚ) / 6097) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by norm_num)]; nlinarith
    linarith
  have e : 514 * uwZ * ((n : ℚ) / 6) = 514 * n / 37182145 := by unfold uwZ; ring
  rw [e]
  constructor <;> nlinarith

/-- **TU partner for `n ≥ P7`.** -/
theorem partner_TUZ {n : ℕ} (hn : 37182145 ≤ n) {A : Finset ℕ} {u : ℕ} (huA : u ∈ A)
    (hA : A ⊆ Icc 1 n) (hu : IsU u) {rs x rh : ℚ} (hrs : rs ≤ rho5 u)
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (hsur : thrZ < rs - mdlZ.FT x - rh) :
    ∃ τ ∈ A, IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rhoT τ := by
  obtain ⟨hu0, hun⟩ := pos_of_mem hA huA
  have hn0 : 0 < n := by omega
  have hq : (0 : ℚ) < n / 6 := by positivity
  have hF : (#((tts n).filter fun τ => rho5 τ < x) : ℚ) ≤ (n / 6) * (mdlZ.FT x + 6 * cR) := by
    rw [tts_eq, filter_filter]
    have hZ : (#{y ∈ Icc 1 n | Tc y ∧ rho5 y < x} : ℚ) ≤ (n / 6) * mdlZ.FT x + cR * n := by
      by_cases hx : x ≤ 1 / 2
      · have h1 : (#{y ∈ Icc 1 n | Tc y ∧ rho5 y < x} : ℚ) ≤ #{y ∈ Icc 1 n | Tc y ∧ rho5 y ≤ 1 / 2} :=
          by exact_mod_cast card_le_card (fun y hy => by
            rw [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1, (hy.2.2.trans_le hx).le⟩)
        have h2 := rankinHalf_le n Tc
        have h3 : 0 ≤ mdlZ.FT x := by
          show 0 ≤ FmL VLc (400 * uwZ + 6 * epsZ) 1 x
          unfold FmL; rw [if_pos hx]
        unfold cR; nlinarith
      · push Not at hx
        have h1 := cntT_lt_all vlc_tab sp_eq hn0 (aT := 400 * uwZ + 6 * epsZ)
          (by have := uwZ_ge hn; linarith) hx
        have e : mdlZ.FT x = 400 * uwZ + 6 * epsZ + 1 * gsum VLc x := by
          show FmL VLc (400 * uwZ + 6 * epsZ) 1 x = _
          unfold FmL; rw [if_neg (not_le.2 hx)]; rfl
        rw [e]
        have : (0 : ℚ) ≤ cR * n := by unfold cR; positivity
        linarith
    have : cR * (n : ℚ) = (n / 6) * (6 * cR) := by ring
    linarith
  have hT := thr_pow hn hu0 hun
  exact (tu_partner_exists (W := omega5 u) (THR := 514 * uwZ) hu0 (coprime6_of_U hu) hrs le_rfl
    hF hr (by unfold thrZ at hsur; unfold cR; linarith) hT.2 hn0).imp
    fun τ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4.trans (rho5_le_rhoT τ)⟩

/-- **UU partner for `n ≥ P7`.** -/
theorem partner_UUZ {n : ℕ} (hn : 37182145 ≤ n) {A : Finset ℕ} {u : ℕ} (huA : u ∈ A)
    (hA : A ⊆ Icc 1 n) {rs y kl : ℚ} (hrs : rs ≤ rho5 u)
    (hk : kl * (n / 6) ≤ (kA A : ℚ)) (hsur : thrZ < kl - mdlZ.FU y - 2 * (1 - rs)) :
    ∃ v ∈ A, IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rhoT v := by
  obtain ⟨hu0, hun⟩ := pos_of_mem hA huA
  have hn0 : 0 < n := by omega
  have hq : (0 : ℚ) < n / 6 := by positivity
  have hF : (#((uns n).filter fun v => rho5 v < y) : ℚ) ≤ (n / 6) * (mdlZ.FU y + 6 * cR) := by
    rw [uns_eq, filter_filter]
    have hZ : (#{v ∈ Icc 1 n | Uc v ∧ rho5 v < y} : ℚ) ≤ (n / 6) * mdlZ.FU y + cR * n := by
      by_cases hy : y ≤ 1 / 2
      · have h1 : (#{v ∈ Icc 1 n | Uc v ∧ rho5 v < y} : ℚ) ≤ #{v ∈ Icc 1 n | Uc v ∧ rho5 v ≤ 1 / 2} :=
          by exact_mod_cast card_le_card (fun v hv => by
            rw [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1, (hv.2.2.trans_le hy).le⟩)
        have h2 := rankinHalf_le n Uc
        have h3 : 0 ≤ mdlZ.FU y := by
          show 0 ≤ FmL VLc (533 * uwZ + 6 * epsZ) 2 y
          unfold FmL; rw [if_pos hy]
        unfold cR; nlinarith
      · push Not at hy
        have h1 := cntU_lt_all vlc_tab sp_eq hn0 (aU := 533 * uwZ + 6 * epsZ)
          (by have := uwZ_ge hn; linarith) hy
        have e : mdlZ.FU y = 533 * uwZ + 6 * epsZ + 2 * gsum VLc y := by
          show FmL VLc (533 * uwZ + 6 * epsZ) 2 y = _
          unfold FmL; rw [if_neg (not_le.2 hy)]; rfl
        rw [e]
        have : (0 : ℚ) ≤ cR * n := by unfold cR; positivity
        linarith
    have : cR * (n : ℚ) = (n / 6) * (6 * cR) := by ring
    linarith
  have hT := thr_pow hn hu0 hun
  exact (uu_partner_exists (W := omega5 u) (THR := 514 * uwZ) hA hu0 hrs le_rfl hF hk
    (by unfold thrZ at hsur; unfold cR; linarith) hT.1 hn0).imp
    fun v ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5.trans (rho5_le_rhoT v)⟩

/-! ## The common finish of the strip cores -/

/-- **Finish of a strip core for `n ≥ P7`.**  The capped list `Λ` (positions `≥ t₀`) is
`(q·(2·10⁻⁵ + EZ·uwZ) + 21)`-good (from the certificate); the real bounds `ℓ` dominate both
`qΛ_ρ - 2^ω` (`Λ_ρ` = the same list with `ρ₅`, equal to `Λ` off the tail) and
`2qρρ' - D - 2^ω`; the tail is handled by `tail_good`. -/
theorem strip_finish {n m t0 : ℕ} (hnP : 37182145 ≤ n) {A : Finset ℕ} {X : ℕ → Finset ℕ}
    {b : ℕ → ℕ} (hB : Sockets n m b)
    (hused : ∀ i ≤ m, rho5 (b i) < 1 / 2 → (Dd n A : ℚ) + 1 ≤ Rcnt n (rho5 (b i)))
    {Λ Λρ ℓ : ℕ → ℚ} (ht0 : t0 ≤ 1) (ht0m : t0 ≤ m)
    (hℓ : ∀ dd < m, ℓ dd ≤ (X dd).card)
    (hℓ1 : ∀ dd < m, (n / 6 : ℚ) * Λρ dd - 2 ^ omega5 (b dd * b (dd + 1)) ≤ ℓ dd)
    (hℓ2 : ∀ dd < m, 2 * ((n : ℚ) / 6) * (rho5 (b dd) * rho5 (b (dd + 1))) - Dd n A
      - 2 ^ omega5 (b dd * b (dd + 1)) ≤ ℓ dd)
    (hΛ : ∀ dd < m, ¬ TailD b dd → Λρ dd = Λ dd)
    (hbase : DGood ((n / 6 : ℚ) * (1 / 50000 + EZ * uwZ) + 0 + 21)
      ((((List.range (m - t0)).map (fun i => Λ (t0 + i)) : List ℚ) : Multiset ℚ).map
        ((n / 6 : ℚ) * ·)))
    {I0' : ℚ} (hins : ∀ dd < t0, ¬ TailD b dd → I0' ≤ Λρ dd)
    (hI0 : (t0 : ℚ) + 2 * cR * n ≤ (n / 6 : ℚ) * I0' - EZ * ((n : ℚ) / 6) * uwZ) :
    GoodList m (fun d => (X d).card) := by
  classical
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hn6 : (n : ℚ) = 6 * q := by rw [hqdef]; ring
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < q := by rw [hqdef]; positivity
  have hEq : (n : ℚ) / 400 ≤ EZ * q * uwZ := err_le hnP
  have herr : ∀ dd < m, 400 * (2 : ℚ) ^ omega5 (b dd * b (dd + 1)) ≤
      n * (rho5 (b dd) * rho5 (b (dd + 1))) := by
    intro dd hdd
    have h1 := mem_Icc.1 (hB.mem dd hdd.le)
    have h2 := mem_Icc.1 (hB.mem (dd + 1) hdd)
    exact pow_omega_pair_le hnP (by omega) (by omega) h1.2 h2.2
  have hP01 : ∀ dd, 0 ≤ rho5 (b dd) * rho5 (b (dd + 1)) ∧ rho5 (b dd) * rho5 (b (dd + 1)) ≤ 1 :=
    fun dd => ⟨mul_nonneg (rho5_nonneg _) (rho5_nonneg _),
      mul_le_one₀ (rho5_le_one _) (rho5_nonneg _) (rho5_le_one _)⟩
  have hTm : (((range m).filter (TailD b)).card : ℚ) ≤ 2 * cR * n := tail_total hB
  have hcR : cR = 14828 / 10 ^ 10 := rfl
  refine goodList_of_baseZ (t0 := t0) ht0m (Λ := Λ) (Θ := TailD b) (q := q) (σ := EZ * q * uwZ)
    (Δ := q * (1 / 50000) + 21) (I0 := q * I0' - EZ * q * uwZ)
    (Tm := ((range m).filter (TailD b)).card) hℓ ?_ ?_ ?_ (fun v => tail_good hB hused ?_ v)
    le_rfl ?_ ?_
  · rw [show EZ * q * uwZ + (q * (1 / 50000) + 21) = q * (1 / 50000 + EZ * uwZ) + 0 + 21 by ring]
    exact hbase
  · intro dd hdd _ hnt
    have h1 := hℓ1 dd hdd
    rw [hΛ dd hdd hnt] at h1
    have h2 := herr dd hdd
    have h3 := hP01 dd
    have : (2 : ℚ) ^ omega5 (b dd * b (dd + 1)) ≤ EZ * q * uwZ := by nlinarith
    linarith
  · intro dd hdd hnt
    have h1 := hℓ1 dd (by omega)
    have h0 := hins dd hdd hnt
    have h2 := herr dd (by omega)
    have h3 := hP01 dd
    have : (2 : ℚ) ^ omega5 (b dd * b (dd + 1)) ≤ EZ * q * uwZ := by nlinarith
    have : q * I0' ≤ q * Λρ dd := mul_le_mul_of_nonneg_left h0 hq.le
    linarith
  · intro dd hdd _
    have h1 := hℓ2 dd hdd
    have h2 := herr dd hdd
    rw [hn6] at h2
    rw [← hqdef]
    nlinarith
  · push_cast
    have : (t0 : ℚ) ≤ 1 := by exact_mod_cast ht0
    rw [hcR] at hTm
    nlinarith
  · push_cast
    linarith

/-- `I0' = 1` works whenever `t₀ = 0`. -/
lemma I0_one {n : ℕ} (hnP : 37182145 ≤ n) :
    ((0 : ℕ) : ℚ) + 2 * cR * n ≤ (n / 6 : ℚ) * 1 - EZ * ((n : ℚ) / 6) * uwZ := by
  have : (0 : ℚ) ≤ n := by positivity
  unfold cR EZ uwZ; push_cast; nlinarith

/-- Antitonicity of `DGood` in `Δ`. -/
lemma dgood_anti {Δ Δ' : ℚ} {L : Multiset ℚ} (h : DGood Δ L) (hΔ : Δ' ≤ Δ) : DGood Δ' L := by
  intro i
  refine le_trans (Multiset.card_le_card (Multiset.monotone_filter_right _ ?_)) (h i)
  intro x hx; linarith

end Erdos883.AsymZ2
