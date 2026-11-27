import Erdos883.AsymReduce

/-!
# Rankin constants, kernel-checked (L14)

With `α = 69`, `δ = 1/2` (primes `5 ≤ p`), and `α = 190`, `δ = 9/10` (primes `p ≥ 32`), the
finite products over the candidates `≤ X = 3000` are computed with upward rounding at scale
`2^64` (`rprod`, `decide +kernel`), and the primes `> 3000` are bounded by `prodF_tail_le`.

* `rankinHalf_le`  : `#{x ≤ n, ρ₅(x) ≤ 1/2} ≤ 1.4828e-6 · n` (units and `T`), every `n`
  (manuscript: `f(1/2) ≤ 1.4513e-6`, needs non-integer `α = 68.59` and primes to `2·10^6`);
* `rankinTail_le`  : `#{x ≤ n, h(x) ≤ 9/10} ≤ 4.9324e-6 · n` (manuscript `4.6323e-6`);
* `rankinZ_proved` : `RankinZ (6.416e-6)` (manuscript `ε_tot = 6.1e-6`).

The script `agents/l14/rankin_cert.py` reproduces the two `rprod` values.
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve

/-- Trial divisors (primes up to 53 > √3000). -/
def D53 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

lemma D53_ge2 : ∀ d ∈ D53, 2 ≤ d := by decide

set_option maxRecDepth 100000 in
theorem rprod_half :
    rprod 69 (cand D53 5 3000) (2 ^ 64) ≤ 15765737175659882797739689424799920 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rprod_tail :
    rprod 190 (cand D53 32 3000) (2 ^ 64) ≤ 41926809625313603436336 := by
  decide +kernel

theorem const_half :
    (1 / 2 : ℚ) ^ 69 * ((rprod 69 (cand D53 5 3000) (2 ^ 64) : ℚ) / 2 ^ 64 *
      (1 / (1 - ((69 : ℕ) : ℚ) / (((3000 : ℕ) : ℚ) - ((69 : ℕ) : ℚ))))) ≤ 14828 / 10 ^ 10 := by
  have h : (rprod 69 (cand D53 5 3000) (2 ^ 64) : ℚ) ≤ 15765737175659882797739689424799920 := by
    exact_mod_cast rprod_half
  have h0 : (0 : ℚ) ≤ (rprod 69 (cand D53 5 3000) (2 ^ 64) : ℚ) := by positivity
  calc _ ≤ (1 / 2 : ℚ) ^ 69 * ((15765737175659882797739689424799920 : ℚ) / 2 ^ 64 *
        (1 / (1 - ((69 : ℕ) : ℚ) / (((3000 : ℕ) : ℚ) - ((69 : ℕ) : ℚ))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right h (by positivity)
    _ ≤ 14828 / 10 ^ 10 := by norm_num

theorem const_tail :
    (9 / 10 : ℚ) ^ 190 * ((rprod 190 (cand D53 32 3000) (2 ^ 64) : ℚ) / 2 ^ 64 *
      (1 / (1 - ((190 : ℕ) : ℚ) / (((3000 : ℕ) : ℚ) - ((190 : ℕ) : ℚ))))) ≤ 49324 / 10 ^ 10 := by
  have h : (rprod 190 (cand D53 32 3000) (2 ^ 64) : ℚ) ≤ 41926809625313603436336 := by
    exact_mod_cast rprod_tail
  calc _ ≤ (9 / 10 : ℚ) ^ 190 * ((41926809625313603436336 : ℚ) / 2 ^ 64 *
        (1 / (1 - ((190 : ℕ) : ℚ) / (((3000 : ℕ) : ℚ) - ((190 : ℕ) : ℚ))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right h (by positivity)
    _ ≤ 49324 / 10 ^ 10 := by norm_num

theorem rankinHalf_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (#{x ∈ Icc 1 n | P x ∧ rho5 x ≤ 1 / 2} : ℚ) ≤ 14828 / 10 ^ 10 * n := by
  have := rankin_rho5 n P 69 64 3000 D53 D53_ge2 (by norm_num) (1 / 2) (by norm_num)
  have hn : (0:ℚ) ≤ n := by positivity
  calc _ ≤ _ := this
    _ ≤ (n:ℚ) * (14828 / 10 ^ 10) := mul_le_mul_of_nonneg_left const_half hn
    _ = _ := by ring

theorem rankinTail_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (#{x ∈ Icc 1 n | P x ∧ hTail x ≤ 9 / 10} : ℚ) ≤ 49324 / 10 ^ 10 * n := by
  have := rankin_hTail n P 190 64 3000 D53 D53_ge2 (by norm_num) (9 / 10) (by norm_num)
  have hn : (0:ℚ) ≤ n := by positivity
  calc _ ≤ _ := this
    _ ≤ (n:ℚ) * (49324 / 10 ^ 10) := mul_le_mul_of_nonneg_left const_tail hn
    _ = _ := by ring

/-- **(iii) proved** with `ε = 6.4152e-6` (manuscript: `6.1e-6`). -/
theorem rankinZ_proved : RankinZ (14828 / 10 ^ 10 + 49324 / 10 ^ 10) :=
  rankinZ_of _ _ (fun n => ⟨rankinHalf_le n Uc, rankinHalf_le n Tc⟩)
    (fun n => ⟨rankinTail_le n Uc, rankinTail_le n Tc⟩)

theorem rankinHalf_proved : RankinHalf (14828 / 10 ^ 10) := by
  intro n
  constructor
  · refine le_trans ?_ (rankinHalf_le n Uc)
    exact_mod_cast card_le_card (fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.le⟩)
  · refine le_trans ?_ (rankinHalf_le n Tc)
    exact_mod_cast card_le_card (fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.le⟩)

theorem rankinTail_proved : RankinTail (49324 / 10 ^ 10) := by
  intro n
  constructor
  · refine le_trans ?_ (rankinTail_le n Uc)
    exact_mod_cast card_le_card (fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.le⟩)
  · refine le_trans ?_ (rankinTail_le n Tc)
    exact_mod_cast card_le_card (fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.le⟩)

/-- **(ii) proved** (quantile bounds, all `n`), with `ε = 6.4152e-6`. -/
theorem quantileU_proved : QuantileU (14828 / 10 ^ 10 + 49324 / 10 ^ 10) :=
  quantileU_of_rankin rankinZ_proved

theorem quantileT_proved : QuantileT (14828 / 10 ^ 10 + 49324 / 10 ^ 10) :=
  quantileT_of_rankin rankinZ_proved

theorem rhoQuantileU_proved : RhoQuantileU (14828 / 10 ^ 10 + 49324 / 10 ^ 10) :=
  rhoQuantileU_of_rankin rankinZ_proved

theorem rhoQuantileT_proved : RhoQuantileT (14828 / 10 ^ 10 + 49324 / 10 ^ 10) :=
  rhoQuantileT_of_rankin rankinZ_proved

end Erdos883.Asym
