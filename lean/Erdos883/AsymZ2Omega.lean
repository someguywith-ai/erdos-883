import Erdos883.AsymZexc
import Erdos883.AsymRankinNum

/-!
# Theorem Z2 (G2), part 0: the inclusion–exclusion error relative to `ρ`

* `four_pow_omega_le` : for every `a ≠ 0`, `400 · 4^{ω₅(a)} ≤ max(P7, a) · ρ₅(a)²`.
  Proof: for `ω₅(a) ≤ 6`, `ρ₅(a) ≥ 1/2`; for `ω₅(a) ≥ 7`, `a ρ₅(a)² ≥ ∏_{p ∣ a} (p-1)²/p`, and
  the factors `(p-1)²/(4p)` are `≥ 1` for `p ≥ 7`, `= 4/5` at `p = 5`, while any seven of them
  have product `≥ ∏_{i<7} (L_i - 1)²/(4 L_i) ≥ 546` (sorted exchange, `sorted_prod_ge`).
* `pow_omega_pair_le` : `400 · 2^{ω₅(ab)} ≤ n · ρ₅(a) ρ₅(b)` for `1 ≤ a, b ≤ n`, `n ≥ P7`.
* `rcnt_le` : Rankin for the odd population: `#{x ≤ n : x ∈ U ∪ T, ρ₅(x) ≤ s} ≤ c₆₉ · n · (2s)^69`
  with `c₆₉ = 1.4828·10⁻⁶`, for every `s ≥ 0`.
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve

/-- `(p-1)²/(4p)`. -/
def gO (p : ℕ) : ℚ := ((p : ℚ) - 1) ^ 2 / (4 * p)

lemma gO_nonneg (p : ℕ) (hp : 1 ≤ p) : 0 ≤ gO p := by
  unfold gO; have : (1 : ℚ) ≤ p := by exact_mod_cast hp
  positivity

lemma gO_mono (a b : ℕ) (ha : 5 ≤ a) (hab : a ≤ b) : gO a ≤ gO b := by
  unfold gO
  have ha' : (5 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hb5 : (5 : ℚ) ≤ b := ha'.trans hb'
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have e : ((b : ℚ) - 1) ^ 2 * (4 * a) - ((a : ℚ) - 1) ^ 2 * (4 * b) = 4 * ((b - a) * (a * b - 1)) := by
    ring
  have : (0 : ℚ) ≤ (b - a) * (a * b - 1) := mul_nonneg (sub_nonneg.2 hb') (by nlinarith)
  nlinarith

lemma one_le_gO {p : ℕ} (hp : 7 ≤ p) : 1 ≤ gO p := by
  unfold gO
  have : (7 : ℚ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma gO_five : gO 5 = 4 / 5 := by unfold gO; norm_num

/-- Any finite set of primes `≥ 5` has `∏ gO ≥ 4/5`. -/
lemma prod_gO_ge (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) : 4 / 5 ≤ ∏ p ∈ T, gO p := by
  by_cases h5 : 5 ∈ T
  · rw [← mul_prod_erase T gO h5, gO_five]
    have : 1 ≤ ∏ p ∈ T.erase 5, gO p := by
      apply Erdos883.Asym.one_le_prod_of
      intro p hp
      have h1 := hT p (mem_of_mem_erase hp)
      have h2 := ne_of_mem_erase hp
      refine one_le_gO ?_
      by_contra hlt
      have : p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl
      · exact h2 rfl
      · exact absurd h1.1 (by decide)
    linarith
  · have : 1 ≤ ∏ p ∈ T, gO p := by
      apply Erdos883.Asym.one_le_prod_of
      intro p hp
      have h1 := hT p hp
      refine one_le_gO ?_
      by_contra hlt
      have : p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl
      · exact h5 hp
      · exact absurd h1.1 (by decide)
    linarith

lemma rhoS_sq_mul_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p) :
    rhoS S ^ 2 * ((∏ p ∈ S, p : ℕ) : ℚ) = 4 ^ S.card * ∏ p ∈ S, gO p := by
  calc rhoS S ^ 2 * ((∏ p ∈ S, p : ℕ) : ℚ) = ∏ p ∈ S, ((1 - 1 / (p : ℚ)) ^ 2 * p) := by
        unfold rhoS; push_cast; rw [← prod_pow, ← prod_mul_distrib]
    _ = ∏ p ∈ S, (4 * gO p) := by
        apply prod_congr rfl
        intro p hp
        have : (5 : ℚ) ≤ p := by exact_mod_cast hS p hp
        unfold gO
        field_simp
    _ = 4 ^ S.card * ∏ p ∈ S, gO p := by rw [prod_mul_distrib, prod_const]

/-- **Ω-lemma.** `400 · 4^{ω₅(a)} ≤ max(P7, a) · ρ₅(a)²`. -/
theorem four_pow_omega_le {a : ℕ} (ha : a ≠ 0) :
    400 * (4 : ℚ) ^ omega5 a ≤ max 37182145 (a : ℚ) * rho5 a ^ 2 := by
  set S := P5 a with hSdef
  have hSP : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := P5_prime5 a
  have hr0 : 0 ≤ rho5 a := rho5_nonneg a
  by_cases hw : S.card ≤ 6
  · have hmain := sorted_prod_ge L K 5 L_complete (fun p => 1 - 1 / (p:ℚ))
      (fun p hp => om_nonneg p (by omega)) (fun a b ha hab => om_mono a b (by omega) hab)
      L_ge5 S.card S rfl hSP (by unfold K; omega)
    have hval : ∀ w ≤ 6, (1 / 2 : ℚ) ≤ ∏ i ∈ range w, (1 - 1 / ((L i : ℕ) : ℚ)) := by
      intro w hw
      interval_cases w <;> norm_num [Finset.prod_range_succ, L, Llist]
    have hr : (1 / 2 : ℚ) ≤ rho5 a := (hval _ hw).trans hmain
    have h4 : (4 : ℚ) ^ omega5 a ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) hw
    have hm : (37182145 : ℚ) ≤ max 37182145 (a : ℚ) := le_max_left _ _
    have hsq : (1 / 4 : ℚ) ≤ rho5 a ^ 2 := by nlinarith
    nlinarith
  · push Not at hw
    obtain ⟨C, hCS, hCc⟩ := exists_subset_card_eq (show 7 ≤ S.card by omega)
    have hC7 := sorted_prod_ge L K 5 L_complete gO (fun p hp => gO_nonneg p (by omega))
      gO_mono L_ge5 7 C hCc (fun p hp => hSP p (hCS hp)) (by unfold K; omega)
    have hv7 : (546 : ℚ) ≤ ∏ i ∈ range 7, gO (L i) := by
      norm_num [Finset.prod_range_succ, L, Llist, gO]
    have hrest := prod_gO_ge (S \ C) (fun p hp => hSP p (mem_sdiff.1 hp).1)
    have hprodS : ∏ p ∈ S, gO p = (∏ p ∈ C, gO p) * ∏ p ∈ S \ C, gO p := by
      rw [mul_comm, prod_sdiff hCS]
    have hpos : (0 : ℚ) ≤ ∏ p ∈ C, gO p := prod_nonneg (fun p hp => gO_nonneg p (by
      have := (hSP p (hCS hp)).2; omega))
    have hge : (400 : ℚ) ≤ ∏ p ∈ S, gO p := by
      rw [hprodS]; nlinarith
    have hid := rhoS_sq_mul_prod S (fun p hp => (hSP p hp).2)
    have hle : ((∏ p ∈ S, p : ℕ) : ℚ) ≤ a := by exact_mod_cast prod_P5_le ha (subset_refl _)
    have hm : (a : ℚ) ≤ max 37182145 (a : ℚ) := le_max_right _ _
    have h4 : (0 : ℚ) ≤ 4 ^ S.card := by positivity
    have hrho : rho5 a = rhoS S := rfl
    have hsq0 : 0 ≤ rho5 a ^ 2 := sq_nonneg _
    have : 400 * (4 : ℚ) ^ omega5 a ≤ rho5 a ^ 2 * ((∏ p ∈ S, p : ℕ) : ℚ) := by
      rw [hrho, hid]; unfold omega5; rw [← hSdef]; nlinarith
    calc 400 * (4 : ℚ) ^ omega5 a ≤ rho5 a ^ 2 * ((∏ p ∈ S, p : ℕ) : ℚ) := this
      _ ≤ rho5 a ^ 2 * max 37182145 (a : ℚ) := mul_le_mul_of_nonneg_left (hle.trans hm) hsq0
      _ = _ := by ring

/-- Square-root form: `20 · 2^{ω₅(a)} ≤ √n · ρ₅(a)`, stated squared-free as
`(20 · 2^{ω₅(a)})² ≤ n · ρ₅(a)²` for `a ≤ n`, `n ≥ P7`. -/
theorem two_pow_omega_sq {n a : ℕ} (hn : 37182145 ≤ n) (ha : a ≠ 0) (han : a ≤ n) :
    (20 * (2 : ℚ) ^ omega5 a) ^ 2 ≤ n * rho5 a ^ 2 := by
  have h := four_pow_omega_le ha
  have hm : max 37182145 (a : ℚ) ≤ n := by
    apply max_le <;> exact_mod_cast (by omega : _ ≤ n)
  have e : (20 * (2 : ℚ) ^ omega5 a) ^ 2 = 400 * 4 ^ omega5 a := by
    rw [mul_pow, ← pow_mul, mul_comm (omega5 a) 2, pow_mul]; norm_num
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))

/-- **Pair error.** `400 · 2^{ω₅(ab)} ≤ n · ρ₅(a) ρ₅(b)` for `1 ≤ a, b ≤ n`, `n ≥ P7`. -/
theorem pow_omega_pair_le {n a b : ℕ} (hn : 37182145 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0)
    (han : a ≤ n) (hbn : b ≤ n) :
    400 * (2 : ℚ) ^ omega5 (a * b) ≤ n * (rho5 a * rho5 b) := by
  have h1 := two_pow_omega_sq hn ha han
  have h2 := two_pow_omega_sq hn hb hbn
  have hw := omega5_mul_le ha hb
  have hp : (2 : ℚ) ^ omega5 (a * b) ≤ 2 ^ omega5 a * 2 ^ omega5 b := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hw
  -- (20·2^ωa · 20·2^ωb)² ≤ (n ρa ρb)²
  have hx0 : (0 : ℚ) ≤ 20 * 2 ^ omega5 a := by positivity
  have hy0 : (0 : ℚ) ≤ 20 * 2 ^ omega5 b := by positivity
  have hn0 : (0 : ℚ) ≤ n := by positivity
  have hra := rho5_nonneg a
  have hrb := rho5_nonneg b
  have hsq : ((20 * 2 ^ omega5 a) * (20 * 2 ^ omega5 b) : ℚ) ^ 2 ≤ (n * (rho5 a * rho5 b)) ^ 2 := by
    rw [mul_pow, show (n * (rho5 a * rho5 b) : ℚ) ^ 2 = (n * rho5 a ^ 2) * (n * rho5 b ^ 2) by ring]
    exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hle' : (20 * 2 ^ omega5 a) * (20 * 2 ^ omega5 b) ≤ (n * (rho5 a * rho5 b) : ℚ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  nlinarith

/-- Rankin constant at `α = 69`: `#{ρ₅ ≤ 1/2} ≤ cR · n`. -/
def cR : ℚ := 14828 / 10 ^ 10

/-- **Rankin, scaled.** `#{x ∈ [1,n] : P x, ρ₅(x) ≤ s} ≤ cR · n · (2s)^69` for every `s ≥ 0`. -/
theorem rcnt_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (s : ℚ) (hs : 0 ≤ s) :
    (#{x ∈ Icc 1 n | P x ∧ rho5 x ≤ s} : ℚ) ≤ cR * n * (2 * s) ^ 69 := by
  have h := rankin_rho5 n P 69 64 3000 D53 D53_ge2 (by norm_num) s hs
  set K69 : ℚ := (rprod 69 (cand D53 5 3000) (2 ^ 64) : ℚ) / 2 ^ 64 *
        (1 / (1 - ((69 : ℕ) : ℚ) / (((3000 : ℕ) : ℚ) - ((69 : ℕ) : ℚ)))) with hK
  have hc : (1 / 2 : ℚ) ^ 69 * K69 ≤ cR := const_half
  have hn : (0 : ℚ) ≤ n := by positivity
  have e : s ^ 69 * K69 = (2 * s) ^ 69 * ((1 / 2 : ℚ) ^ 69 * K69) := by
    rw [mul_pow]; ring_nf
  have h2 : s ^ 69 * K69 ≤ (2 * s) ^ 69 * cR := by
    rw [e]; exact mul_le_mul_of_nonneg_left hc (by positivity)
  calc _ ≤ (n : ℚ) * (s ^ 69 * K69) := h
    _ ≤ n * ((2 * s) ^ 69 * cR) := mul_le_mul_of_nonneg_left h2 hn
    _ = _ := by ring

/-- `(2s)^69 ≤ (2s)^k` for `0 ≤ s ≤ 1/2`, `k ≤ 69`. -/
lemma pow69_le {s : ℚ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) {k : ℕ} (hk : k ≤ 69) :
    (2 * s) ^ 69 ≤ (2 * s) ^ k :=
  pow_le_pow_of_le_one (by positivity) (by linarith) hk

end Erdos883.Asym
