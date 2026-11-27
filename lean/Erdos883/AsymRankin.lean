import Erdos883.SieveW
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Asymptotic certificate, ingredient (iii): the Rankin bound (L14)

* `rankin` : for any finite set `Q` of primes, any population predicate `P`, `α : ℕ`, `δ ≥ 0`:
  `#{x ∈ [1,n] : P x ∧ ρ_Q(x) ≤ δ} ≤ n · δ^α · ∏_{p ∈ Q} (1 + g_α(p)/p)`,
  `g_α(p) = (p/(p-1))^α - 1` (Theorem R of the manuscript, per `n`, with the `x/d` count).
* `prodF_tail_le` : `∏_{p ∈ A} (1 + g_α(p)/p) ≤ 1/(1 - α/(X-α))` for any set `A` of naturals
  in `(X, ∞)` (Bernoulli + telescoping), `X > α + 1`.
* `prodF_le_rprod` : a rounded-up product over a candidate list (a superset of the primes in
  `[lo, X]`, obtained by trial division with an unverified divisor list) bounds the finite part.
* `rankinU_half`, `rankinT_half`, `rankinU_tail`, `rankinT_tail` : the resulting bounds, uniform
  in `n`, for `ρ₅(x) ≤ 1/2` and for the large-prime part `h(x) ≤ 9/10`, kernel-checked
  (`decide +kernel`, no `native_decide`).
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve

/-! ## 1. The general inequality -/

/-- `ρ_Q(x) = ∏_{p ∈ Q, p ∣ x} (1 - 1/p)`. -/
def rhoQ (Q : Finset ℕ) (x : ℕ) : ℚ := rhoS (Q.filter (· ∣ x))

/-- `g_α(p) = (p/(p-1))^α - 1`. -/
def gR (α p : ℕ) : ℚ := ((p:ℚ) / ((p:ℚ) - 1)) ^ α - 1

lemma one_le_ratio {p : ℕ} (hp : 2 ≤ p) : (1:ℚ) ≤ (p:ℚ) / ((p:ℚ) - 1) := by
  have : (2:ℚ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

lemma gR_nonneg {α p : ℕ} (hp : 2 ≤ p) : 0 ≤ gR α p := by
  unfold gR
  linarith [one_le_pow₀ (one_le_ratio hp) (n := α)]

lemma subset_filter_dvd_iff {Q T : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hT : T ⊆ Q) (x : ℕ) :
    T ⊆ Q.filter (· ∣ x) ↔ (∏ p ∈ T, p) ∣ x := by
  constructor
  · intro h
    exact prod_primes_dvd T (fun p hp => ⟨hQ p (hT hp), (mem_filter.1 (h hp)).2⟩)
  · intro h p hp
    exact mem_filter.2 ⟨hT hp, dvd_trans (dvd_prod_of_mem _ hp) h⟩

lemma inv_rhoS_pow {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) (α : ℕ) :
    (1 / rhoS S) ^ α = ∏ p ∈ S, (1 + gR α p) := by
  unfold rhoS gR
  rw [one_div, ← prod_inv_distrib, ← prod_pow]
  apply prod_congr rfl
  intro p hp
  have : (2:ℚ) ≤ p := by exact_mod_cast hS p hp
  have h1 : (1 - 1 / (p:ℚ))⁻¹ = (p:ℚ) / ((p:ℚ) - 1) := by
    field_simp
  rw [h1]; ring

/-- **Theorem R (Rankin), finite form.** -/
theorem rankin (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (α : ℕ) (δ : ℚ) (hδ : 0 ≤ δ) :
    (#{x ∈ Icc 1 n | P x ∧ rhoQ Q x ≤ δ} : ℚ) ≤ n * δ ^ α * ∏ p ∈ Q, (1 + gR α p / p) := by
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (hQ p hp).two_le
  set w : Finset ℕ → ℚ := fun T => ∏ p ∈ T, gR α p with hw
  have hw0 : ∀ T ⊆ Q, 0 ≤ w T := fun T hT => prod_nonneg (fun p hp => gR_nonneg (hQ2 p (hT hp)))
  -- pointwise bound
  have hpt : ∀ x ∈ Icc 1 n, (if P x ∧ rhoQ Q x ≤ δ then (1:ℚ) else 0) ≤
      δ ^ α * ∑ T ∈ Q.powerset, (if (∏ p ∈ T, p) ∣ x then w T else 0) := by
    intro x _
    have hsum : ∑ T ∈ Q.powerset, (if (∏ p ∈ T, p) ∣ x then w T else 0) =
        ∏ p ∈ Q.filter (· ∣ x), (1 + gR α p) := by
      have e : ∀ T ∈ Q.powerset, (if (∏ p ∈ T, p) ∣ x then w T else 0) =
          if T ∈ (Q.filter (· ∣ x)).powerset then w T else 0 := by
        intro T hT
        rw [mem_powerset] at hT
        have hiff := subset_filter_dvd_iff hQ hT x
        by_cases h : (∏ p ∈ T, p) ∣ x
        · have h' : T ∈ (Q.filter (· ∣ x)).powerset := mem_powerset.2 (hiff.2 h)
          simp [h, h']
        · have h' : T ∉ (Q.filter (· ∣ x)).powerset := fun h' => h (hiff.1 (mem_powerset.1 h'))
          simp [h, h']
      rw [sum_congr rfl e, ← sum_filter]
      have hfil : Q.powerset.filter (· ∈ (Q.filter (· ∣ x)).powerset) = (Q.filter (· ∣ x)).powerset := by
        ext T; simp only [mem_filter, mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (filter_subset _ _), h⟩⟩
      rw [hfil]
      have := prod_add (fun p => gR α p) (fun _ => (1:ℚ)) (Q.filter (· ∣ x))
      simp only [prod_const_one, mul_one] at this
      rw [show (∏ p ∈ Q.filter (· ∣ x), (1 + gR α p)) = ∏ p ∈ Q.filter (· ∣ x), (gR α p + 1) by
        apply prod_congr rfl; intro p _; ring, this]
    rw [hsum]
    have hS2 : ∀ p ∈ Q.filter (· ∣ x), 2 ≤ p := fun p hp => hQ2 p (mem_filter.1 hp).1
    have hprod1 : 1 ≤ ∏ p ∈ Q.filter (· ∣ x), (1 + gR α p) := by
      rw [← inv_rhoS_pow hS2]
      apply one_le_pow₀
      have hpos : 0 < rhoS (Q.filter (· ∣ x)) := by
        unfold rhoS; apply prod_pos; intro p hp
        have : (2:ℚ) ≤ p := by exact_mod_cast hS2 p hp
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      rw [le_div_iff₀ hpos, one_mul]; exact rhoS_le_one _
    by_cases hx : P x ∧ rhoQ Q x ≤ δ
    · rw [if_pos hx]
      have hpos : 0 < rhoQ Q x := by
        unfold rhoQ rhoS; apply prod_pos; intro p hp
        have : (2:ℚ) ≤ p := by exact_mod_cast hS2 p hp
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hd : 1 ≤ δ / rhoQ Q x := by rw [le_div_iff₀ hpos, one_mul]; exact hx.2
      have : (δ / rhoQ Q x) ^ α = δ ^ α * ∏ p ∈ Q.filter (· ∣ x), (1 + gR α p) := by
        rw [← inv_rhoS_pow hS2, div_eq_mul_one_div, mul_pow]; rfl
      rw [← this]; exact one_le_pow₀ hd
    · rw [if_neg hx]
      exact mul_nonneg (pow_nonneg hδ _) (by linarith)
  calc (#{x ∈ Icc 1 n | P x ∧ rhoQ Q x ≤ δ} : ℚ)
      = ∑ x ∈ Icc 1 n, (if P x ∧ rhoQ Q x ≤ δ then (1:ℚ) else 0) := card_filter_eq_sum _ _
    _ ≤ ∑ x ∈ Icc 1 n, δ ^ α * ∑ T ∈ Q.powerset, (if (∏ p ∈ T, p) ∣ x then w T else 0) :=
        sum_le_sum hpt
    _ = δ ^ α * ∑ T ∈ Q.powerset, w T * (#{x ∈ Icc 1 n | (∏ p ∈ T, p) ∣ x} : ℚ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl
        intro T _
        rw [card_filter_eq_sum, mul_sum]
        apply sum_congr rfl
        intro x _
        split_ifs <;> simp
    _ ≤ δ ^ α * ∑ T ∈ Q.powerset, w T * ((n:ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ _)
        apply sum_le_sum
        intro T hT
        apply mul_le_mul_of_nonneg_left _ (hw0 T (mem_powerset.1 hT))
        rw [card_dvd]
        exact Nat.cast_div_le
    _ = n * δ ^ α * ∏ p ∈ Q, (1 + gR α p / p) := by
        have := prod_add (fun p => gR α p / p) (fun _ => (1:ℚ)) Q
        simp only [prod_const_one, mul_one] at this
        rw [show (∏ p ∈ Q, (1 + gR α p / p)) = ∏ p ∈ Q, (gR α p / p + 1) by
          apply prod_congr rfl; intro p _; ring, this, mul_sum, mul_sum]
        apply sum_congr rfl
        intro T _
        rw [hw]
        push_cast
        rw [prod_div_distrib]
        ring

/-! ## 2. Tail bound beyond `X` (Bernoulli + telescoping) -/

lemma prod_one_add_le {ι : Type*} [DecidableEq ι] (A : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ A, 0 ≤ a i) (hs : ∑ i ∈ A, a i < 1) :
    ∏ i ∈ A, (1 + a i) ≤ 1 / (1 - ∑ i ∈ A, a i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [sum_insert hi] at hs ⊢
    rw [prod_insert hi]
    have hai := ha i (mem_insert_self i A)
    have hA : ∀ j ∈ A, 0 ≤ a j := fun j hj => ha j (mem_insert_of_mem hj)
    have hs0 : 0 ≤ ∑ j ∈ A, a j := sum_nonneg hA
    have ih' := ih hA (by linarith)
    calc (1 + a i) * ∏ j ∈ A, (1 + a j) ≤ (1 + a i) * (1 / (1 - ∑ j ∈ A, a j)) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ ≤ 1 / (1 - (a i + ∑ j ∈ A, a j)) := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

/-- Bernoulli: for `p > α`, `g_α(p) ≤ α/(p-α)`. -/
lemma gR_le {α p : ℕ} (hp : α < p) : gR α p ≤ (α:ℚ) / ((p:ℚ) - α) := by
  unfold gR
  have hp' : (α:ℚ) < p := by exact_mod_cast hp
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpos : (0:ℚ) < p := by linarith
  have hb := one_add_mul_le_pow (a := -(1 / (p:ℚ))) (by
    have : 1 / (p:ℚ) ≤ 1 := by rw [div_le_one hpos]; exact hp1
    linarith) α
  -- (1 - 1/p)^α ≥ 1 - α/p > 0
  have hlow : 0 < 1 - (α:ℚ) / p := by rw [sub_pos, div_lt_one hpos]; exact hp'
  have hq : ((p:ℚ) / ((p:ℚ) - 1)) ^ α = 1 / (1 - 1 / (p:ℚ)) ^ α := by
    rw [one_div, ← inv_pow]
    congr 1
    by_cases h1 : (p:ℚ) = 1
    · rw [h1]; norm_num
    · have : (p:ℚ) - 1 ≠ 0 := sub_ne_zero.2 h1
      field_simp
  rw [hq]
  have hb' : 1 - (α:ℚ) / p ≤ (1 - 1 / (p:ℚ)) ^ α := by
    have : (1:ℚ) + (α:ℚ) * -(1 / (p:ℚ)) = 1 - α / p := by ring
    rw [← this]; simpa [sub_eq_add_neg] using hb
  have hpow_pos : 0 < (1 - 1 / (p:ℚ)) ^ α := lt_of_lt_of_le hlow hb'
  have : 1 / (1 - 1 / (p:ℚ)) ^ α ≤ 1 / (1 - (α:ℚ) / p) := one_div_le_one_div_of_le hlow hb'
  have e : 1 / (1 - (α:ℚ) / p) - 1 = α / (p - α) := by
    have : (p:ℚ) - α ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Telescoping sum. -/
lemma sum_Ioc_telescope (α X : ℕ) (d : ℕ) :
    ∑ k ∈ Ioc X (X + d), (1 / ((k:ℚ) - α - 1) - 1 / ((k:ℚ) - α)) =
      1 / ((X:ℚ) + 1 - α - 1) - 1 / ((X:ℚ) + d + 1 - α - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show X + (d + 1) = X + d + 1 by ring, sum_Ioc_succ_top (by omega), ih]
    push_cast; ring

/-- **Tail product bound**: for any finite set `A` of naturals `> X` with `X > α + 1`,
`∏_{k ∈ A} (1 + g_α(k)/k) ≤ 1/(1 - α/(X - α))`. -/
theorem prodF_tail_le (α X : ℕ) (hX : 2 * α + 1 < X) (A : Finset ℕ) (hA : ∀ k ∈ A, X < k) :
    ∏ k ∈ A, (1 + gR α k / k) ≤ 1 / (1 - (α:ℚ) / ((X:ℚ) - α)) := by
  have hXa : 2 * (α:ℚ) + 1 < X := by exact_mod_cast hX
  set N := A.sup id with hN
  have hAN : A ⊆ Ioc X (X + (N - X)) := by
    intro k hk
    have : k ≤ N := le_sup (f := id) hk
    have := hA k hk
    simp only [mem_Ioc]; omega
  -- termwise bound
  have hterm : ∀ k ∈ A, gR α k / k ≤ α * (1 / ((k:ℚ) - α - 1) - 1 / ((k:ℚ) - α)) := by
    intro k hk
    have hk : X < k := hA k hk
    have hk' : (X:ℚ) < k := by exact_mod_cast hk
    have hg := gR_le (α := α) (p := k) (by omega)
    have hkpos : (0:ℚ) < k := by linarith
    have h1 : (0:ℚ) < (k:ℚ) - α - 1 := by linarith
    have h2 : (0:ℚ) < (k:ℚ) - α := by linarith
    have e : (α:ℚ) * (1 / ((k:ℚ) - α - 1) - 1 / ((k:ℚ) - α)) =
        α / (((k:ℚ) - α - 1) * ((k:ℚ) - α)) := by
      rw [div_sub_div _ _ h1.ne' h2.ne']
      ring
    rw [e]
    have hα : (0:ℚ) ≤ α := by positivity
    calc gR α k / k ≤ (α / ((k:ℚ) - α)) / k := div_le_div_of_nonneg_right hg hkpos.le
      _ = α / (k * ((k:ℚ) - α)) := by rw [div_div, mul_comm]
      _ ≤ α / (((k:ℚ) - α - 1) * ((k:ℚ) - α)) := by
          apply div_le_div_of_nonneg_left hα (mul_pos h1 h2)
          apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hnn : ∀ k ∈ Ioc X (X + (N - X)), 0 ≤ (α:ℚ) * (1 / ((k:ℚ) - α - 1) - 1 / ((k:ℚ) - α)) := by
    intro k hk
    have hk : X < k := (mem_Ioc.1 hk).1
    have hk' : (X:ℚ) < k := by exact_mod_cast hk
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by linarith) (by linarith)
  have hsum : ∑ k ∈ A, gR α k / k ≤ (α:ℚ) / ((X:ℚ) - α) := by
    calc ∑ k ∈ A, gR α k / k ≤ ∑ k ∈ A, (α:ℚ) * (1 / ((k:ℚ) - α - 1) - 1 / ((k:ℚ) - α)) :=
          sum_le_sum hterm
      _ ≤ ∑ k ∈ Ioc X (X + (N - X)), (α:ℚ) * (1 / ((k:ℚ) - α - 1) - 1 / ((k:ℚ) - α)) :=
          sum_le_sum_of_subset_of_nonneg hAN (fun k hk _ => hnn k hk)
      _ = α * (1 / ((X:ℚ) + 1 - α - 1) - 1 / ((X:ℚ) + ((N - X : ℕ) : ℚ) + 1 - α - 1)) := by
          rw [← mul_sum, sum_Ioc_telescope]
      _ ≤ (α:ℚ) / ((X:ℚ) - α) := by
          have h2 : 0 ≤ 1 / ((X:ℚ) + ((N - X : ℕ) : ℚ) + 1 - α - 1) := by
            apply div_nonneg zero_le_one
            have : (0:ℚ) ≤ ((N - X : ℕ) : ℚ) := by positivity
            linarith
          have e : (X:ℚ) + 1 - α - 1 = X - α := by ring
          rw [e, mul_sub, mul_one_div]
          have : 0 ≤ (α:ℚ) * (1 / ((X:ℚ) + ((N - X : ℕ) : ℚ) + 1 - α - 1)) :=
            mul_nonneg (by positivity) h2
          linarith
  have hlt : (α:ℚ) / ((X:ℚ) - α) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hnn' : ∀ k ∈ A, 0 ≤ gR α k / k := fun k hk =>
    div_nonneg (gR_nonneg (by have := hA k hk; omega)) (by positivity)
  calc ∏ k ∈ A, (1 + gR α k / k) ≤ 1 / (1 - ∑ k ∈ A, gR α k / k) :=
        prod_one_add_le A _ hnn' (lt_of_le_of_lt hsum hlt)
    _ ≤ 1 / (1 - (α:ℚ) / ((X:ℚ) - α)) := by
        apply one_div_le_one_div_of_le (by linarith)
        linarith

/-! ## 3. Rounded product over a candidate list -/

/-- Numerator and denominator of `1 + g_α(k)/k = (k(k-1)^α + k^α - (k-1)^α) / (k (k-1)^α)`. -/
def fNum (α k : ℕ) : ℕ := k * (k - 1) ^ α + k ^ α - (k - 1) ^ α
def fDen (α k : ℕ) : ℕ := k * (k - 1) ^ α

lemma fFrac {α k : ℕ} (hk : 2 ≤ k) : 1 + gR α k / k = (fNum α k : ℚ) / (fDen α k : ℚ) := by
  unfold fNum fDen gR
  have hle : (k - 1) ^ α ≤ k ^ α := Nat.pow_le_pow_left (by omega) _
  rw [Nat.cast_sub (by nlinarith [Nat.zero_le (k * (k-1)^α)])]
  push_cast
  rw [Nat.cast_sub (by omega)]
  push_cast
  have hk' : (2:ℚ) ≤ k := by exact_mod_cast hk
  have h1 : (k:ℚ) - 1 ≠ 0 := by linarith
  have h0 : (k:ℚ) ≠ 0 := by linarith
  rw [div_pow]
  field_simp
  ring

/-- Rounded-up running product, at scale `2^K` (numerator only). -/
def rprod (α : ℕ) : List ℕ → ℕ → ℕ
  | [], u => u
  | k :: ks, u => rprod α ks ((u * fNum α k + fDen α k - 1) / fDen α k)

lemma ceil_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℚ) / b ≤ ((a + b - 1) / b : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have : a ≤ b * ((a + b - 1) / b) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; exact Nat.zero_le _
    · omega
  have : (a:ℚ) ≤ (b:ℚ) * (((a + b - 1) / b : ℕ) : ℚ) := by exact_mod_cast this
  linarith

theorem le_rprod (α : ℕ) : ∀ (l : List ℕ) (u : ℕ), (∀ k ∈ l, 2 ≤ k) →
    (u : ℚ) * (l.map (fun k => 1 + gR α k / k)).prod ≤ rprod α l u := by
  intro l
  induction l with
  | nil => intro u _; simp [rprod]
  | cons k ks ih =>
    intro u hl
    have hk := hl k (by simp)
    have hks : ∀ k ∈ ks, 2 ≤ k := fun k' hk' => hl k' (by simp [hk'])
    simp only [List.map_cons, List.prod_cons, rprod]
    have hD : 0 < fDen α k := by
      unfold fDen; exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    have hrest : 0 ≤ (ks.map (fun k => 1 + gR α k / k)).prod := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hy
      have := gR_nonneg (α := α) (hks k' hk')
      have : (0:ℚ) ≤ k' := by positivity
      positivity
    have hc := ceil_div_ge (u * fNum α k) (fDen α k) hD
    calc (u:ℚ) * ((1 + gR α k / k) * (ks.map (fun k => 1 + gR α k / k)).prod)
        = ((u * fNum α k : ℕ) : ℚ) / (fDen α k : ℚ) * (ks.map (fun k => 1 + gR α k / k)).prod := by
          rw [fFrac hk]; push_cast; ring
      _ ≤ (((u * fNum α k + fDen α k - 1) / fDen α k : ℕ) : ℚ) *
            (ks.map (fun k => 1 + gR α k / k)).prod := mul_le_mul_of_nonneg_right hc hrest
      _ ≤ _ := ih _ hks

/-- Candidates in `[lo, X]` surviving trial division by `D` (a superset of the primes there,
whatever `D` is, as long as its elements are `≥ 2`). -/
def cand (D : List ℕ) (lo X : ℕ) : List ℕ :=
  (List.range' lo (X + 1 - lo)).filter (fun k => D.all (fun d => !(k % d == 0) || d == k))

lemma prime_mem_cand {D : List ℕ} (hD : ∀ d ∈ D, 2 ≤ d) {lo X p : ℕ} (hp : p.Prime)
    (h1 : lo ≤ p) (h2 : p ≤ X) : p ∈ cand D lo X := by
  unfold cand
  rw [List.mem_filter]
  refine ⟨List.mem_range'_1.2 ⟨h1, by omega⟩, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  by_cases hdk : p % d = 0
  · have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero hdk
    rcases hp.eq_one_or_self_of_dvd d hdv with h | h
    · have := hD d hd; omega
    · simp [h]
  · simp [hdk]

lemma cand_nodup (D : List ℕ) (lo X : ℕ) : (cand D lo X).Nodup :=
  (List.nodup_range' (step := 1) (by omega)).filter _

lemma one_le_prod_of {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi]
    have h1 := h i (mem_insert_self i s)
    have h2 := ih (fun j hj => h j (mem_insert_of_mem hj))
    nlinarith

lemma one_le_fR {α k : ℕ} (hk : 2 ≤ k) : 1 ≤ 1 + gR α k / k := by
  have := gR_nonneg (α := α) hk
  have : (0:ℚ) ≤ k := by positivity
  have : 0 ≤ gR α k / k := by positivity
  linarith

/-- **Uniform bound on the Rankin product.** For every `N`, the product over the primes in
`[lo, N]` is at most `(rprod/2^K) · 1/(1 - α/(X-α))`. -/
theorem prodF_primes_le (α K lo X : ℕ) (D : List ℕ) (hD : ∀ d ∈ D, 2 ≤ d) (hlo : 2 ≤ lo)
    (hX : 2 * α + 1 < X) (N : ℕ) :
    ∏ p ∈ (Icc lo N).filter Nat.Prime, (1 + gR α p / p) ≤
      (rprod α (cand D lo X) (2 ^ K) : ℚ) / 2 ^ K * (1 / (1 - (α:ℚ) / ((X:ℚ) - α))) := by
  set S := (Icc lo N).filter Nat.Prime
  set S1 := S.filter (· ≤ X)
  set S2 := S.filter (fun p => ¬ p ≤ X)
  have hsplit : ∏ p ∈ S, (1 + gR α p / p) =
      (∏ p ∈ S1, (1 + gR α p / p)) * ∏ p ∈ S2, (1 + gR α p / p) :=
    (prod_filter_mul_prod_filter_not S _ _).symm
  have hS2 : ∏ p ∈ S2, (1 + gR α p / p) ≤ 1 / (1 - (α:ℚ) / ((X:ℚ) - α)) :=
    prodF_tail_le α X hX S2 (fun k hk => by
      simp only [S2, mem_filter, not_le] at hk; exact hk.2)
  have hcand2 : ∀ k ∈ cand D lo X, 2 ≤ k := by
    intro k hk
    unfold cand at hk
    rw [List.mem_filter, List.mem_range'_1] at hk
    omega
  have hS1 : ∏ p ∈ S1, (1 + gR α p / p) ≤ (rprod α (cand D lo X) (2 ^ K) : ℚ) / 2 ^ K := by
    have hsub : S1 ⊆ (cand D lo X).toFinset := by
      intro p hp
      simp only [S1, S, mem_filter, mem_Icc] at hp
      exact List.mem_toFinset.2 (prime_mem_cand hD hp.1.2 hp.1.1.1 hp.2)
    have h1 : ∏ p ∈ S1, (1 + gR α p / p) ≤ ∏ p ∈ (cand D lo X).toFinset, (1 + gR α p / p) := by
      rw [← prod_sdiff hsub]
      have hge : 1 ≤ ∏ p ∈ (cand D lo X).toFinset \ S1, (1 + gR α p / p) :=
        one_le_prod_of (fun i hi => one_le_fR (hcand2 i (List.mem_toFinset.1 (mem_sdiff.1 hi).1)))
      have hnn : 0 ≤ ∏ p ∈ S1, (1 + gR α p / p) :=
        le_trans zero_le_one (one_le_prod_of (fun i hi => one_le_fR (hcand2 i (List.mem_toFinset.1 (hsub hi)))))
      nlinarith
    rw [List.prod_toFinset _ (cand_nodup D lo X)] at h1
    have h2 := le_rprod α (cand D lo X) (2 ^ K) hcand2
    push_cast at h2
    rw [le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℚ) ≤ 2 ^ K)
    linarith [mul_comm ((List.map (fun k => 1 + gR α k / k) (cand D lo X)).prod) ((2:ℚ) ^ K)]
  rw [hsplit]
  have hnn1 : 0 ≤ ∏ p ∈ S1, (1 + gR α p / p) :=
    le_trans zero_le_one (one_le_prod_of (fun i hi => by
      simp only [S1, S, mem_filter, mem_Icc] at hi; exact one_le_fR (by have := hi.1.2.two_le; omega)))
  have hnn2 : 0 ≤ ∏ p ∈ S2, (1 + gR α p / p) :=
    le_trans zero_le_one (one_le_prod_of (fun i hi => by
      simp only [S2, S, mem_filter, mem_Icc] at hi; exact one_le_fR (by have := hi.1.2.two_le; omega)))
  calc (∏ p ∈ S1, (1 + gR α p / p)) * ∏ p ∈ S2, (1 + gR α p / p)
      ≤ ((rprod α (cand D lo X) (2 ^ K) : ℚ) / 2 ^ K) * ∏ p ∈ S2, (1 + gR α p / p) :=
        mul_le_mul_of_nonneg_right hS1 hnn2
    _ ≤ _ := mul_le_mul_of_nonneg_left hS2 (by positivity)

/-! ## 4. Specialisation to `ρ₅` and to the large-prime part -/

/-- Large-prime part `h(x) = ∏_{p ∣ x, p > 31} (1 - 1/p)`. -/
def hTail (x : ℕ) : ℚ := rhoS ((P5 x).filter (31 < ·))

lemma rhoQ_rho5 {n x : ℕ} (hx : x ∈ Icc 1 n) :
    rhoQ ((Icc 5 n).filter Nat.Prime) x = rho5 x := by
  unfold rhoQ rho5
  congr 1
  ext p
  rw [mem_P5]
  simp only [mem_filter, mem_Icc] at hx ⊢
  constructor
  · rintro ⟨⟨⟨h5, _⟩, hp⟩, hd⟩; exact ⟨hp, hd, by omega, h5⟩
  · rintro ⟨hp, hd, hx0, h5⟩
    exact ⟨⟨⟨h5, (Nat.le_of_dvd (by omega) hd).trans hx.2⟩, hp⟩, hd⟩

lemma rhoQ_hTail {n x : ℕ} (hx : x ∈ Icc 1 n) :
    rhoQ ((Icc 32 n).filter Nat.Prime) x = hTail x := by
  unfold rhoQ hTail
  congr 1
  ext p
  simp only [mem_filter, mem_Icc, mem_P5] at hx ⊢
  constructor
  · rintro ⟨⟨⟨h5, _⟩, hp⟩, hd⟩; exact ⟨⟨hp, hd, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨hp, hd, hx0, h5⟩, h31⟩
    exact ⟨⟨⟨by omega, (Nat.le_of_dvd (by omega) hd).trans hx.2⟩, hp⟩, hd⟩

/-- Generic corollary (any population, any `δ`). -/
theorem rankin_rho5 (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (α K X : ℕ) (D : List ℕ)
    (hD : ∀ d ∈ D, 2 ≤ d) (hX : 2 * α + 1 < X) (δ : ℚ) (hδ : 0 ≤ δ) :
    (#{x ∈ Icc 1 n | P x ∧ rho5 x ≤ δ} : ℚ) ≤
      n * (δ ^ α * ((rprod α (cand D 5 X) (2 ^ K) : ℚ) / 2 ^ K *
        (1 / (1 - (α:ℚ) / ((X:ℚ) - α))))) := by
  have e : #{x ∈ Icc 1 n | P x ∧ rho5 x ≤ δ} =
      #{x ∈ Icc 1 n | P x ∧ rhoQ ((Icc 5 n).filter Nat.Prime) x ≤ δ} := by
    congr 1
    apply filter_congr
    intro x hx
    rw [rhoQ_rho5 hx]
  rw [e]
  refine (rankin n P _ (fun p hp => (mem_filter.1 hp).2) α δ hδ).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (prodF_primes_le α K 5 X D hD (by norm_num) hX n) (by positivity)

theorem rankin_hTail (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (α K X : ℕ) (D : List ℕ)
    (hD : ∀ d ∈ D, 2 ≤ d) (hX : 2 * α + 1 < X) (δ : ℚ) (hδ : 0 ≤ δ) :
    (#{x ∈ Icc 1 n | P x ∧ hTail x ≤ δ} : ℚ) ≤
      n * (δ ^ α * ((rprod α (cand D 32 X) (2 ^ K) : ℚ) / 2 ^ K *
        (1 / (1 - (α:ℚ) / ((X:ℚ) - α))))) := by
  have e : #{x ∈ Icc 1 n | P x ∧ hTail x ≤ δ} =
      #{x ∈ Icc 1 n | P x ∧ rhoQ ((Icc 32 n).filter Nat.Prime) x ≤ δ} := by
    congr 1
    apply filter_congr
    intro x hx
    rw [rhoQ_hTail hx]
  rw [e]
  refine (rankin n P _ (fun p hp => (mem_filter.1 hp).2) α δ hδ).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (prodF_primes_le α K 32 X D hD (by norm_num) hX n) (by positivity)

end Erdos883.Asym
