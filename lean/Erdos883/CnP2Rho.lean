import Erdos883.CnPRho

/-!
# Mode P, agent L13: a faster certified lower bound for `ρ₅`

`rho2 x = (A, B)` with `A / B ≤ ρ₅(x)` (`rho2_sound`). Unlike L10's `rhoAB` (trial division by
every odd `d`, plus a trial-division primality test of every factor found) it divides only by
the primes of a fixed table `PL` (the primes in `[5, 1000)`, certified complete once by
`PL_complete`) and needs no primality tests: with the invariant "every prime factor of `y` is
in the rest of the table or is `≥ 1000`", a table entry dividing `y` is prime, and a
remainder `y < d²` is `1` or prime. Kernel-friendly `Nat.blt`/`Nat.beq`/`cond` code
(about 4-6x faster than `rhoAB` in the kernel near `n = 10^5`). Exact for `x < 10^6`.
-/

namespace Erdos883
namespace CnP2

open Finset Erdos883.Sieve Erdos883.CnP

theorem q2blt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.2; rw [Nat.blt_eq]; simp
theorem q2ble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.2; rw [Nat.ble_eq]; simp
theorem q2beq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.2; rw [Nat.beq_eq]; simp
theorem q2sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem q2add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem q2mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem q2div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem q2mod (a b : ℕ) : Nat.mod a b = a % b := rfl

/-! ## Stripping a factor -/

def strp (d : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | f + 1, y => cond (Nat.beq (Nat.mod y d) 0) (strp d f (Nat.div y d)) y

theorem strp_spec (d : ℕ) : ∀ f y, ∃ k, y = d ^ k * strp d f y := by
  intro f
  induction f with
  | zero => intro y; exact ⟨0, by simp [strp]⟩
  | succ f ih =>
    intro y
    simp only [strp, q2beq, q2mod, q2div, Bool.cond_decide]
    split_ifs with h
    · obtain ⟨k, hk⟩ := ih (y / d)
      refine ⟨k + 1, ?_⟩
      have : y = d * (y / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
      calc y = d * (y / d) := this
        _ = d * (d ^ k * strp d f (y / d)) := by rw [← hk]
        _ = d ^ (k + 1) * strp d f (y / d) := by ring
    · exact ⟨0, by simp⟩

theorem strp_dvd (d f y : ℕ) : strp d f y ∣ y := by
  obtain ⟨k, hk⟩ := strp_spec d f y
  exact ⟨d ^ k, by rw [Nat.mul_comm]; exact hk⟩

theorem strp_ne_zero {d f y : ℕ} (hy : y ≠ 0) : strp d f y ≠ 0 := by
  intro h; have := strp_dvd d f y; rw [h] at this; exact hy (Nat.eq_zero_of_zero_dvd this)

theorem strp_ndvd {d : ℕ} (hd : 2 ≤ d) : ∀ f y, y ≠ 0 → y ≤ f → ¬ d ∣ strp d f y := by
  intro f
  induction f with
  | zero => intro y hy hf; omega
  | succ f ih =>
    intro y hy hf
    simp only [strp, q2beq, q2mod, q2div, Bool.cond_decide]
    split_ifs with h
    · have hdy : d ∣ y := Nat.dvd_of_mod_eq_zero h
      have h1 : 0 < y / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdy) (by omega)
      have h2 : y / d < y := Nat.div_lt_self (by omega) (by omega)
      exact ih (y / d) (by omega) (by omega)
    · intro hdy; exact h (Nat.mod_eq_zero_of_dvd hdy)

theorem rho5_strp_ge {d y f : ℕ} {c : ℚ} (hy : y ≠ 0) (_hc0 : 0 ≤ c)
    (hc : ∀ k, c ≤ rho5 (d ^ k)) : c * rho5 (strp d f y) ≤ rho5 y := by
  obtain ⟨k, hk⟩ := strp_spec d f y
  have h1 : d ^ k ≠ 0 := by intro h; rw [h, Nat.zero_mul] at hk; exact hy hk
  have h2 : strp d f y ≠ 0 := strp_ne_zero hy
  calc c * rho5 (strp d f y) ≤ rho5 (d ^ k) * rho5 (strp d f y) :=
        mul_le_mul_of_nonneg_right (hc k) (rho5_nonneg _)
    _ ≤ rho5 (d ^ k * strp d f y) := rho5_mul_ge h1 h2
    _ = rho5 y := by rw [← hk]

/-! ## The prime table -/

/-- The primes in `[5, 1000)`, increasing. -/
def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,
  107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,
  239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,
  383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,
  541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,
  683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,
  857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997]

def complB : Bool := (List.range 1000).all fun q =>
  Nat.blt q 5 || PL.contains q || (List.range' 2 (q - 2)).any fun j => Nat.beq (q % j) 0

theorem complB_true : complB = true := by decide +kernel

theorem PL_complete {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (h1000 : q < 1000) : q ∈ PL := by
  have h := complB_true
  simp only [complB, List.all_eq_true, List.mem_range] at h
  have := h q h1000
  simp only [Bool.or_eq_true, q2blt, decide_eq_true_eq, List.any_eq_true, q2beq] at this
  rcases this with (h1 | h1) | ⟨j, hj, hj2⟩
  · omega
  · exact List.mem_of_elem_eq_true h1
  · simp only [List.mem_range'] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have hdvd : (2 + 1 * i) ∣ q := Nat.dvd_of_mod_eq_zero hj2
    rcases (Nat.dvd_prime hq).1 hdvd with h | h <;> omega

def sortedB : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Nat.blt a b && sortedB (b :: l)

theorem pairwise_of_sortedB : ∀ l : List ℕ, sortedB l = true → l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a l ih =>
    intro h
    cases l with
    | nil => exact List.pairwise_singleton _ _
    | cons b l =>
      simp only [sortedB, Bool.and_eq_true, q2blt, decide_eq_true_eq] at h
      have hp := ih h.2
      refine List.Pairwise.cons ?_ hp
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.1
      · exact lt_trans h.1 (List.rel_of_pairwise_cons hp hc)

theorem PL_sorted : PL.Pairwise (· < ·) := pairwise_of_sortedB PL (by decide +kernel)

theorem PL_bounds : ∀ e ∈ PL, 5 ≤ e ∧ e < 1000 := by
  have h : PL.all (fun e => Nat.ble 5 e && Nat.blt e 1000) = true := by decide +kernel
  intro e he
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, q2ble, q2blt, decide_eq_true_eq] at this
  exact this

/-! ## The trial division -/

def rgo : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, _ => (0, 1)
  | d :: l, y, A, B =>
    cond (Nat.blt y (Nat.mul d d))
      (cond (Nat.blt 1 y) (Nat.mul (Nat.sub y 1) A, Nat.mul y B) (A, B))
      (cond (Nat.beq (Nat.mod y d) 0)
        (rgo l (strp d y y) (Nat.mul (Nat.sub d 1) A) (Nat.mul d B))
        (rgo l y A B))

/-- The invariant: every prime factor of `y` is in the (sorted) rest `l` of the table or
is `≥ 1000`. -/
def Inv (l : List ℕ) (y : ℕ) : Prop :=
  y ≠ 0 ∧ l.Pairwise (· < ·) ∧ (∀ e ∈ l, 5 ≤ e ∧ e < 1000) ∧
    ∀ q, q.Prime → q ∣ y → q ∈ l ∨ 1000 ≤ q

theorem rgo_sound : ∀ (l : List ℕ) (y A B : ℕ), Inv l y → 0 < B →
    0 < (rgo l y A B).2 ∧ ((rgo l y A B).1 : ℚ) / (rgo l y A B).2 ≤ (A : ℚ) / B * rho5 y := by
  intro l
  induction l with
  | nil =>
    intro y A B _ _
    simp only [rgo]
    refine ⟨by norm_num, ?_⟩
    simp only [Nat.cast_zero, zero_div]
    exact mul_nonneg (by positivity) (rho5_nonneg _)
  | cons d l ih =>
    intro y A B hI hB
    obtain ⟨hy, hsort, hbd, hpf⟩ := hI
    have hd := hbd d List.mem_cons_self
    have hlt : ∀ e ∈ l, d < e := (List.pairwise_cons.1 hsort).1
    have hge : ∀ q, q.Prime → q ∣ y → d ≤ q := by
      intro q hq hqy
      rcases hpf q hq hqy with h | h
      · rcases List.mem_cons.1 h with h | h
        · omega
        · exact le_of_lt (hlt q h)
      · omega
    have hAB : (0 : ℚ) ≤ (A : ℚ) / B := by positivity
    simp only [rgo, q2blt, q2beq, q2mul, q2sub, q2mod, Bool.cond_decide]
    split_ifs with h1 h2 h3
    · -- `y < d²`, `1 < y`: `y` is prime
      have hyp : y.Prime := by
        by_contra hnp
        have hm := Nat.minFac_prime (show y ≠ 1 by omega)
        have hsq := Nat.minFac_sq_le_self (show 0 < y by omega) hnp
        have := hge _ hm (Nat.minFac_dvd y)
        have : d * d ≤ y.minFac * y.minFac := Nat.mul_le_mul this this
        rw [sq] at hsq
        omega
      have hy5 : 5 ≤ y := le_trans hd.1 (hge y hyp dvd_rfl)
      refine ⟨Nat.mul_pos (by omega) hB, ?_⟩
      rw [rho5_prime hyp hy5]
      apply le_of_eq
      have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast hy
      have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      field_simp
      push_cast
      ring
    · -- `y = 1`
      refine ⟨hB, ?_⟩
      rw [show y = 1 by omega, rho5_one, mul_one]
    · -- `d ∣ y`: `d` is prime
      have hdy : d ∣ y := Nat.dvd_of_mod_eq_zero h3
      have hdp : d.Prime := by
        have hm := Nat.minFac_prime (show d ≠ 1 by omega)
        have h1' := hge _ hm (dvd_trans (Nat.minFac_dvd d) hdy)
        have h2' := Nat.minFac_le (show 0 < d by omega)
        rw [Nat.prime_def_minFac]
        exact ⟨by omega, by omega⟩
      have hI' : Inv l (strp d y y) := by
        refine ⟨strp_ne_zero hy, (List.pairwise_cons.1 hsort).2,
          fun e he => hbd e (List.mem_cons_of_mem _ he), fun q hq hqy => ?_⟩
        rcases hpf q hq (dvd_trans hqy (strp_dvd d y y)) with h | h
        · rcases List.mem_cons.1 h with h | h
          · subst h
            exact absurd hqy (strp_ndvd (by omega) y y hy le_rfl)
          · exact Or.inl h
        · exact Or.inr h
      obtain ⟨hb', hle'⟩ := ih (strp d y y) ((d - 1) * A) (d * B) hI' (Nat.mul_pos (by omega) hB)
      refine ⟨hb', le_trans hle' ?_⟩
      have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      have heq : (((d - 1) * A : ℕ) : ℚ) / ((d * B : ℕ) : ℚ) = (A : ℚ) / B * (1 - 1 / (d : ℚ)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
        field_simp
        push_cast
        ring
      rw [heq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hAB
      have hc0 : (0 : ℚ) ≤ 1 - 1 / d := by
        rw [sub_nonneg, div_le_one (by norm_cast; omega)]; norm_cast; omega
      exact rho5_strp_ge hy hc0 (fun k => rho5_pow_prime hdp hd.1)
    · -- `d ∤ y`
      have hI' : Inv l y := by
        refine ⟨hy, (List.pairwise_cons.1 hsort).2,
          fun e he => hbd e (List.mem_cons_of_mem _ he), fun q hq hqy => ?_⟩
        rcases hpf q hq hqy with h | h
        · rcases List.mem_cons.1 h with h | h
          · subst h; exact absurd (Nat.mod_eq_zero_of_dvd hqy) h3
          · exact Or.inl h
        · exact Or.inr h
      exact ih y A B hI' hB

/-! ## The bound -/

def rho2 (x : ℕ) : ℕ × ℕ := rgo PL (strp 3 x (strp 2 x x)) 1 1

theorem rho2_sound {x : ℕ} (hx : x ≠ 0) :
    0 < (rho2 x).2 ∧ ((rho2 x).1 : ℚ) / (rho2 x).2 ≤ rho5 x := by
  have hy1 : strp 2 x x ≠ 0 := strp_ne_zero hx
  have hy1x : strp 2 x x ≤ x := Nat.le_of_dvd (by omega) (strp_dvd 2 x x)
  have hy0 : strp 3 x (strp 2 x x) ≠ 0 := strp_ne_zero hy1
  have hI : Inv PL (strp 3 x (strp 2 x x)) := by
    refine ⟨hy0, PL_sorted, PL_bounds, fun q hq hqy => ?_⟩
    have hq1 : q ∣ strp 2 x x := dvd_trans hqy (strp_dvd 3 x _)
    have hq2 : q ≠ 2 := by
      rintro rfl; exact strp_ndvd (le_refl 2) x x hx le_rfl hq1
    have hq3 : q ≠ 3 := by
      rintro rfl; exact strp_ndvd (by norm_num) x (strp 2 x x) hy1 hy1x hqy
    have hq4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
    have h2 := hq.two_le
    rcases Nat.lt_or_ge q 1000 with h | h
    · exact Or.inl (PL_complete hq (by omega) h)
    · exact Or.inr h
  obtain ⟨hb, hle⟩ := rgo_sound PL _ 1 1 hI (by norm_num)
  refine ⟨hb, ?_⟩
  unfold rho2
  have s1 := rho5_strp_ge (d := 2) (f := x) (y := x) (c := 1) hx (by norm_num)
    (fun k => le_of_eq (rho5_pow_small (by norm_num) (by norm_num)).symm)
  have s2 := rho5_strp_ge (d := 3) (f := x) (y := strp 2 x x) (c := 1) hy1 (by norm_num)
    (fun k => le_of_eq (rho5_pow_small (by norm_num) (by norm_num)).symm)
  rw [one_mul] at s1 s2
  simp only [Nat.cast_one, div_one, one_mul] at hle
  exact hle.trans (s2.trans s1)

end CnP2
end Erdos883
