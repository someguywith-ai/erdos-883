import Erdos883.AsymZ2Tail
import Erdos883.LinkStrat
import Erdos883.LinkList

/-!
# Theorem Z2 (G2), part 3: the adaptive discard and per-pair demand bounds

* **Adaptive discard** (R5 Lemma 2.1, rank form).  With `S₀ = A ∩ (T ∪ U)` and `D = D(A)` the
  number of missing even numbers, keep the top `|S₀| - D` elements `W₀` of `S₀` (key order
  `(ρ₅, x)`) and discard the bottom `D`.  Every kept vertex `y` has rank `≥ D + 1` in `S₀`, hence
  `D + 1 ≤ Rcnt n (ρ₅ y)` (`kept_rcnt`).  The reduced set `A' = A ∖ (S₀ ∖ W₀)` loses exactly `D`
  odd vertices (`discard_card`), which the budget `k = D + r + 1` pays for.
* `TUStrategy.mono` : a strategy in `A' ⊆ A` is a strategy in `A`.
* `tu_demand_ge` : every TU demand has at least `2 q ρρ' - D - 2^{ω₅(b_d b_{d+1})}` candidates.
* `tu_sockets` : the sockets of a TU strategy satisfy `Sockets`.
-/

namespace Erdos883.AsymZ2

open Finset Erdos883.Sieve Erdos883.Asym Erdos883.Assembly Erdos883.Link Erdos883.Cn

/-- Odd part of `A`. -/
def S0 (A : Finset ℕ) : Finset ℕ := A.filter (fun x => IsT x ∨ IsU x)

/-- Kept odd vertices: the top `|S₀| - D` of `S₀`. -/
noncomputable def W0 (A : Finset ℕ) (D : ℕ) : Finset ℕ := (win (S0 A) ((S0 A).card - D)).toFinset

/-- The reduced set. -/
noncomputable def Ared (A : Finset ℕ) (D : ℕ) : Finset ℕ := A \ (S0 A \ W0 A D)

lemma W0_sub (A : Finset ℕ) (D : ℕ) : W0 A D ⊆ S0 A := by
  intro y hy
  rw [W0, List.mem_toFinset] at hy
  exact win_mem hy

lemma card_W0 (A : Finset ℕ) (D : ℕ) : (W0 A D).card = (S0 A).card - D := by
  rw [W0, List.toFinset_card_of_nodup (win_nodup _ _), length_win _ (Nat.sub_le _ _)]

lemma Ared_sub (A : Finset ℕ) (D : ℕ) : Ared A D ⊆ A := sdiff_subset

lemma mem_W0_of {A : Finset ℕ} {D y : ℕ} (hy : y ∈ Ared A D) (hc : IsT y ∨ IsU y) :
    y ∈ W0 A D := by
  rw [Ared, mem_sdiff] at hy
  by_contra h
  exact hy.2 (mem_sdiff.2 ⟨mem_filter.2 ⟨hy.1, hc⟩, h⟩)

/-- Every kept vertex has rank `≥ D + 1` in `S₀`. -/
lemma kept_rank {A : Finset ℕ} {D y : ℕ} (hy : y ∈ W0 A D) : D + 1 ≤ rkρ (S0 A) y := by
  rw [W0, List.mem_toFinset] at hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
  have h := win_rank (subset_refl (S0 A)) (K := (S0 A).card - D) (c := (S0 A).card)
    (Nat.sub_le _ _) le_rfl i hi
  have hlen := hi
  rw [length_win _ (Nat.sub_le _ _)] at hlen
  omega

/-- **Adaptive discard, the key inequality**: `D + 1 ≤ Rcnt n (ρ₅ y)` for every kept `y`. -/
theorem kept_rcnt {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) {D y : ℕ} (hy : y ∈ W0 A D) :
    (D : ℚ) + 1 ≤ Rcnt n (rho5 y) := by
  have h1 := kept_rank hy
  have h2 : rkρ (S0 A) y ≤ Rcnt n (rho5 y) := by
    rw [rkρ_eq]
    apply card_le_card
    intro x hx
    rw [mem_filter] at hx
    have hxS := mem_filter.1 hx.1
    rw [mem_filter]
    exact ⟨hA hxS.1, hxS.2, rho_le_of_key_le hx.2⟩
  have : D + 1 ≤ Rcnt n (rho5 y) := h1.trans h2
  exact_mod_cast this

lemma S0_card (A : Finset ℕ) : (S0 A).card = (A.filter IsT).card + (A.filter IsU).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp [S0, mem_filter, mem_union]; tauto
  · rw [disjoint_left]; intro x h1 h2
    exact T_ne_U (mem_filter.1 h1).2 (mem_filter.1 h2).2 rfl

lemma Ared_odd (A : Finset ℕ) (D : ℕ) : S0 (Ared A D) = W0 A D := by
  ext y
  constructor
  · intro hy
    rw [S0, mem_filter] at hy
    exact mem_W0_of hy.1 hy.2
  · intro hy
    have hS := W0_sub A D hy
    rw [S0, mem_filter] at hS ⊢
    refine ⟨?_, hS.2⟩
    rw [Ared, mem_sdiff]
    exact ⟨hS.1, fun h => (mem_sdiff.1 h).2 hy⟩

/-- **Cardinalities after the discard**: `a' + k' + D = a + k` (when `D ≤ |S₀|`). -/
theorem discard_card {A : Finset ℕ} {D : ℕ} (hD : D ≤ (S0 A).card) :
    ((Ared A D).filter IsT).card + ((Ared A D).filter IsU).card + D =
      (A.filter IsT).card + (A.filter IsU).card := by
  have h1 := S0_card (Ared A D)
  have h2 := S0_card A
  rw [Ared_odd, card_W0] at h1
  omega

lemma filter_Ared_sub (A : Finset ℕ) (D : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Ared A D).filter P ⊆ A.filter P := filter_subset_filter _ (Ared_sub A D)

/-! ## Strategies in a subset -/

/-- A TU strategy in `A' ⊆ A` is one in `A` (same data). -/
def TUStrategy.mono {A' A : Finset ℕ} {m : ℕ} (h : A' ⊆ A) (S : TUStrategy A' m) :
    TUStrategy A m where
  t := S.t
  j := S.j
  τ := S.τ
  w := S.w
  ht := S.ht
  hj := S.hj
  hm := S.hm
  hτA := fun i hi => h (S.hτA i hi)
  hτT := S.hτT
  hτ := S.hτ
  hwA := fun i hi => h (S.hwA i hi)
  hwU := S.hwU
  hw := S.hw
  hdef := S.hdef

/-! ## Sockets of a TU strategy -/

theorem tu_cls {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) :
    ∀ i ≤ m, bTU S.t S.τ S.w i ∈ A ∧ (IsT (bTU S.t S.τ S.w i) ∨ IsU (bTU S.t S.τ S.w i)) ∧
      (S.t ≤ i → IsU (bTU S.t S.τ S.w i)) := by
  intro i hi
  have := S.hm
  unfold bTU
  by_cases h : i < S.t
  · rw [ite_eq_left h]
    exact ⟨S.hτA i h, Or.inl (S.hτT i h), fun h' => absurd h' (not_le.2 h)⟩
  · rw [ite_eq_right h]
    exact ⟨S.hwA _ (by omega), Or.inr (S.hwU _ (by omega)), fun _ => S.hwU _ (by omega)⟩

theorem tu_inj {A : Finset ℕ} {m : ℕ} (S : TUStrategy A m) :
    ∀ i ≤ m, ∀ i' ≤ m, bTU S.t S.τ S.w i = bTU S.t S.τ S.w i' → i = i' := by
  intro i hi i' hi' heq
  have := S.hm
  have hcls : ∀ i ≤ m, (i < S.t ∧ bTU S.t S.τ S.w i = S.τ i ∧ IsT (bTU S.t S.τ S.w i)) ∨
      (¬ i < S.t ∧ bTU S.t S.τ S.w i = S.w (i - S.t) ∧ IsU (bTU S.t S.τ S.w i)) := by
    intro i hi
    unfold bTU
    by_cases h : i < S.t
    · left; rw [ite_eq_left h]; exact ⟨h, rfl, S.hτT i h⟩
    · right; rw [ite_eq_right h]; exact ⟨h, rfl, S.hwU _ (by omega)⟩
  rcases hcls i hi with ⟨h, e, c⟩ | ⟨h, e, c⟩ <;>
    rcases hcls i' hi' with ⟨h', e', c'⟩ | ⟨h', e', c'⟩
  · rw [e, e'] at heq; exact S.hτ i h i' h' heq
  · exact absurd heq (T_ne_U c c')
  · exact absurd heq.symm (T_ne_U c' c)
  · rw [e, e'] at heq; have := S.hw _ (by omega) _ (by omega) heq; omega

theorem tu_sockets {n : ℕ} {A : Finset ℕ} {m : ℕ} (hA : A ⊆ Icc 1 n) (S : TUStrategy A m) :
    Sockets n m (bTU S.t S.τ S.w) :=
  ⟨fun i hi => hA (tu_cls S i hi).1, fun i hi => (tu_cls S i hi).2.1, tu_inj S⟩

/-! ## Per-pair demand bound -/

/-- **Every TU demand** has at least `2 q ρ(b_d) ρ(b_{d+1}) - D - 2^{ω₅(b_d b_{d+1})}`
candidates (`q = n/6`). -/
theorem tu_demand_ge {n : ℕ} {A : Finset ℕ} {m : ℕ} (hA : A ⊆ Icc 1 n) (hn : 0 < n)
    (S : TUStrategy A m) (d : ℕ) (hd : d < m) :
    2 * ((n : ℚ) / 6) * (rho5 (bTU S.t S.τ S.w d) * rho5 (bTU S.t S.τ S.w (d + 1))) - Dd n A
      - 2 ^ omega5 (bTU S.t S.τ S.w d * bTU S.t S.τ S.w (d + 1)) ≤ #(S.demands d) := by
  set b := bTU S.t S.τ S.w with hb
  have hq : (0 : ℚ) < n / 6 := by positivity
  set dq : ℚ := (Dd n A : ℚ) / (n / 6) with hdq
  have hdq0 : 0 ≤ dq := by positivity
  have hDdq : (Dd n A : ℚ) = dq * (n / 6) := by rw [hdq]; field_simp
  have h1 := tu_cls S d (by omega)
  have h2 := tu_cls S (d + 1) (by omega)
  obtain ⟨ha0, han⟩ := pos_of_mem hA h1.1
  obtain ⟨hb0, hbn⟩ := pos_of_mem hA h2.1
  have hra : 0 ≤ rho5 (b d) ∧ rho5 (b d) ≤ rho5 (b d) := ⟨rho5_nonneg _, le_rfl⟩
  have hrb : 0 ≤ rho5 (b (d + 1)) ∧ rho5 (b (d + 1)) ≤ rho5 (b (d + 1)) :=
    ⟨rho5_nonneg _, le_rfl⟩
  have hP0 : 0 ≤ rho5 (b d) * rho5 (b (d + 1)) := mul_nonneg hra.1 hrb.1
  have hω : omega5 (b d * b (d + 1)) ≤ omega5 (b d * b (d + 1)) := le_rfl
  show _ ≤ ((#(demandTU A S.t S.τ S.w d) : ℕ) : ℚ)
  unfold demandTU demand
  by_cases hdt : d < S.t
  · have e : (A.filter fun x => PosClass S.t (block S.t S.τ) d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsE x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_left hdt]
    rw [e]
    have hDE : (#(ens n \ A) : ℚ) ≤ dq * (n / 6) := by
      rw [← hDdq]; exact_mod_cast card_ens_sdiff_le n A
    have h := conn_box ha0 hb0 (coprime2_of_odd h1.2.1) (coprime2_of_odd h2.2.1) hra hrb hω hDE
    unfold connLB at h
    have hmin : min dq 2 ≤ dq := min_le_left _ _
    have : (n / 6 : ℚ) * (2 * (rho5 (b d) * rho5 (b (d + 1))) - dq) ≤
        (n / 6 : ℚ) * (2 * (rho5 (b d) * rho5 (b (d + 1))) - min dq 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    rw [hDdq]
    linarith
  · have e : (A.filter fun x => PosClass S.t (block S.t S.τ) d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsLink (block S.t S.τ) x ∧ Nat.Coprime (b d) x ∧
          Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_right hdt]
    rw [e]
    have hu1 := h1.2.2 (not_lt.1 hdt)
    have hu2 := h2.2.2 (by omega)
    have hD : (Dd n A : ℚ) ≤ (dq + 0) * (n / 6) := by rw [add_zero, hDdq]
    have hr : (Rr n A : ℚ) ≤ ((Rr n A : ℚ) / (n / 6)) * (n / 6) := by
      rw [div_mul_cancel₀ _ hq.ne']
    have hblk : (#(block S.t S.τ) : ℚ) ≤ ((S.t : ℚ) / (n / 6)) * (n / 6) + 0 := by
      rw [div_mul_cancel₀ _ hq.ne', add_zero]; exact_mod_cast card_block_le _ _
    have h := link_box (block S.t S.τ) ha0 hb0 (coprime6_of_U hu1) (coprime6_of_U hu2) hra hrb hω
      hD hr hblk le_rfl
    unfold linkLB at h
    have hm1 : 3 * (rho5 (b d) * rho5 (b (d + 1))) - dq - 0 ≤
        max 0 (3 * (rho5 (b d) * rho5 (b (d + 1))) - dq - 0) +
          max 0 (rho5 (b d) * rho5 (b (d + 1)) - (Rr n A : ℚ) / (n / 6) - (S.t : ℚ) / (n / 6)) :=
      le_trans (le_max_right _ _) (le_add_of_nonneg_right (le_max_left _ _))
    have := mul_le_mul_of_nonneg_left hm1 hq.le
    rw [hDdq]
    nlinarith

end Erdos883.AsymZ2
