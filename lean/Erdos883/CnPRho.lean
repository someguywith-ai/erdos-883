import Erdos883.Sieve

/-!
# Mode P of C(n), agent L10: certified lower bounds for `ρ₅`

* `primeB`: trial-division primality test (`primeB p = true → p.Prime`);
* `rhoAB x = (A, B)` with `A / B ≤ ρ₅(x)` (`rhoAB_sound`), computed by trial division
  (exact for every `x`, but only the lower bound is proved and needed);
* `checkLo Q l`: the packed table `Q` (40 bits per entry; entry `a` read as `qv Q a / 2^32`) is
  nondecreasing along `l` and below `ρ₅` entrywise, hence `qv Q a / 2^32 ≤ ρ₅ x` for every `x`
  in `l.drop a` (`checkLo_sound`).
-/

namespace Erdos883
namespace CnP

open Finset Erdos883.Sieve

/-! ## Primality by trial division -/

def primeGo : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, e, p => if p < e * e then true else if p % e = 0 then false else primeGo f (e + 1) p

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && primeGo p 2 p

theorem primeGo_sound (p : ℕ) (hp : 2 ≤ p) : ∀ (f e : ℕ), 2 ≤ e →
    (∀ e', 2 ≤ e' → e' < e → p % e' ≠ 0) → primeGo f e p = true → p.Prime := by
  intro f
  induction f with
  | zero => intro e _ _ h; simp [primeGo] at h
  | succ f ih =>
    intro e he hlow h
    simp only [primeGo] at h
    split_ifs at h with h1 h2
    · by_contra hnp
      have hq := Nat.minFac_prime (show p ≠ 1 by omega)
      have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
      have hdvd := Nat.minFac_dvd p
      have hq2 := hq.two_le
      by_cases hlt : p.minFac < e
      · exact hlow _ hq2 hlt (Nat.mod_eq_zero_of_dvd hdvd)
      · have : e * e ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
        rw [sq] at hsq
        omega
    · exact ih (e + 1) (by omega) (fun e' h1' h2' => by
        rcases Nat.lt_or_ge e' e with h | h
        · exact hlow e' h1' h
        · have : e' = e := by omega
          subst this; exact h2) h

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact primeGo_sound p h.1 p 2 le_rfl (fun e' h1 h2 => by omega) h.2

/-! ## Stripping a factor -/

def stripD : ℕ → ℕ → ℕ → ℕ
  | 0, _, y => y
  | f + 1, d, y => if 2 ≤ d ∧ y ≠ 0 ∧ y % d = 0 then stripD f d (y / d) else y

theorem stripD_spec : ∀ (f d y : ℕ), ∃ k, y = d ^ k * stripD f d y := by
  intro f
  induction f with
  | zero => intro d y; exact ⟨0, by simp [stripD]⟩
  | succ f ih =>
    intro d y
    simp only [stripD]
    split_ifs with h
    · obtain ⟨k, hk⟩ := ih d (y / d)
      refine ⟨k + 1, ?_⟩
      have : y = d * (y / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2)).symm
      calc y = d * (y / d) := this
        _ = d * (d ^ k * stripD f d (y / d)) := by rw [← hk]
        _ = d ^ (k + 1) * stripD f d (y / d) := by ring
    · exact ⟨0, by simp⟩

/-! ## `ρ₅` of prime powers -/

theorem P5_eq_empty_of_lt {p k : ℕ} (hp1 : 1 ≤ p) (hp : p < 5) : P5 (p ^ k) = ∅ := by
  ext q
  simp only [mem_P5, Finset.notMem_empty, iff_false]
  rintro ⟨hq, hdvd, hne, h5⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp at hdvd; subst hdvd; exact Nat.not_prime_one hq
  · have := Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow hdvd)
    omega

theorem rho5_pow_small {p k : ℕ} (hp1 : 1 ≤ p) (hp : p < 5) : rho5 (p ^ k) = 1 := by
  unfold rho5; rw [P5_eq_empty_of_lt hp1 hp]; simp [rhoS]

theorem rho5_pow_prime {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    1 - 1 / (p : ℚ) ≤ rho5 (p ^ k) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : rho5 (p ^ 0) = 1 := by
      unfold rho5 P5; simp [rhoS]
    rw [this]
    have : (0:ℚ) ≤ 1 / p := by positivity
    linarith
  · have : P5 (p ^ k) = {p} := by
      unfold P5
      rw [Nat.primeFactors_prime_pow (by omega) hp]
      simp [h5]
    unfold rho5; rw [this]; simp [rhoS]

theorem rho5_zero : rho5 0 = 1 := by unfold rho5 P5; simp [rhoS]
theorem rho5_one : rho5 1 = 1 := by unfold rho5 P5; simp [rhoS]

theorem rho5_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : rho5 p = 1 - 1 / (p : ℚ) := by
  have : P5 p = {p} := by unfold P5; rw [hp.primeFactors]; simp [h5]
  unfold rho5; rw [this]; simp [rhoS]

/-- Stripping all factors `d` of `y` (with `ρ₅(d^k) ≥ c`) costs at most a factor `c`. -/
theorem rho5_strip_ge {d y f : ℕ} {c : ℚ} (hy : y ≠ 0) (hc0 : 0 ≤ c)
    (hc : ∀ k, c ≤ rho5 (d ^ k)) : c * rho5 (stripD f d y) ≤ rho5 y := by
  obtain ⟨k, hk⟩ := stripD_spec f d y
  have h1 : d ^ k ≠ 0 := by intro h; rw [h, Nat.zero_mul] at hk; exact hy hk
  have h2 : stripD f d y ≠ 0 := by intro h; rw [h, Nat.mul_zero] at hk; exact hy hk
  calc c * rho5 (stripD f d y) ≤ rho5 (d ^ k) * rho5 (stripD f d y) :=
        mul_le_mul_of_nonneg_right (hc k) (rho5_nonneg _)
    _ ≤ rho5 (d ^ k * stripD f d y) := rho5_mul_ge h1 h2
    _ = rho5 y := by rw [← hk]

/-! ## The lower bound `rhoAB` -/

def rhoGo : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 1)
  | f + 1, d, y =>
    if y ≤ 1 then (1, 1)
    else if y < d * d then (if primeB y && decide (5 ≤ y) then (y - 1, y) else (0, 1))
    else if y % d = 0 then
      (if primeB d && decide (5 ≤ d) then
        ((d - 1) * (rhoGo f (d + 2) (stripD y d y)).1, d * (rhoGo f (d + 2) (stripD y d y)).2)
       else (0, 1))
    else rhoGo f (d + 2) y

def RhoLB (r : ℕ × ℕ) (y : ℕ) : Prop := 0 < r.2 ∧ (r.1 : ℚ) / r.2 ≤ rho5 y ∧ 0 ≤ (r.1 : ℚ) / r.2

theorem rhoLB_zero (y : ℕ) : RhoLB (0, 1) y := ⟨by norm_num, by simp [rho5_nonneg], by simp⟩

theorem rhoGo_sound : ∀ (f d y : ℕ), RhoLB (rhoGo f d y) y := by
  intro f
  induction f with
  | zero => intro d y; exact rhoLB_zero y
  | succ f ih =>
    intro d y
    simp only [rhoGo]
    split_ifs with h1 h2 h3 h4 h5
    · refine ⟨by norm_num, ?_, by norm_num⟩
      rcases Nat.lt_or_ge y 1 with h | h
      · rw [show y = 0 by omega, rho5_zero]; norm_num
      · rw [show y = 1 by omega, rho5_one]; norm_num
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      have hp := primeB_sound h3.1
      refine ⟨by simp; omega, ?_, by positivity⟩
      rw [rho5_prime hp h3.2]
      simp only
      rw [Nat.cast_sub (by omega)]
      have : (y : ℚ) ≠ 0 := by norm_cast; omega
      field_simp
      simp
    · exact rhoLB_zero y
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
      have hp := primeB_sound h5.1
      obtain ⟨hb, hle, hnn⟩ := ih (d + 2) (stripD y d y)
      refine ⟨Nat.mul_pos (by omega) hb, ?_, ?_⟩
      · have hd0 : (d : ℚ) ≠ 0 := by norm_cast; omega
        have heq : (((d - 1) * (rhoGo f (d + 2) (stripD y d y)).1 : ℕ) : ℚ) /
            ((d * (rhoGo f (d + 2) (stripD y d y)).2 : ℕ) : ℚ) =
            (1 - 1 / (d : ℚ)) * (((rhoGo f (d + 2) (stripD y d y)).1 : ℚ) /
              (rhoGo f (d + 2) (stripD y d y)).2) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
          field_simp
          push_cast
          ring
        rw [heq]
        have hc0 : (0 : ℚ) ≤ 1 - 1 / d := by
          rw [sub_nonneg, div_le_one (by norm_cast; omega)]; norm_cast; omega
        calc (1 - 1 / (d : ℚ)) * (((rhoGo f (d + 2) (stripD y d y)).1 : ℚ) /
              (rhoGo f (d + 2) (stripD y d y)).2)
            ≤ (1 - 1 / (d : ℚ)) * rho5 (stripD y d y) := mul_le_mul_of_nonneg_left hle hc0
          _ ≤ rho5 y := rho5_strip_ge (by omega) hc0 (fun k => rho5_pow_prime hp h5.2)
      · rw [Nat.cast_mul, Nat.cast_mul]; positivity
    · exact rhoLB_zero y
    · exact ih (d + 2) y

def rhoAB (x : ℕ) : ℕ × ℕ := rhoGo x 5 (stripD x 3 (stripD x 2 x))

theorem rhoAB_sound (x : ℕ) : RhoLB (rhoAB x) x := by
  obtain ⟨hb, hle, hnn⟩ := rhoGo_sound x 5 (stripD x 3 (stripD x 2 x))
  refine ⟨hb, ?_, hnn⟩
  unfold rhoAB
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx
    rw [rho5_zero]
    calc _ ≤ rho5 _ := hle
      _ ≤ 1 := rho5_le_one _
  · have hx1 : stripD x 2 x ≠ 0 := by
      obtain ⟨k, hk⟩ := stripD_spec x 2 x
      intro h; rw [h, Nat.mul_zero] at hk; omega
    have s1 := rho5_strip_ge (d := 2) (f := x) (y := x) (c := 1) (by omega) (by norm_num)
      (fun k => le_of_eq (rho5_pow_small (by norm_num) (by norm_num)).symm)
    have s2 := rho5_strip_ge (d := 3) (f := x) (y := stripD x 2 x) (c := 1) hx1 (by norm_num)
      (fun k => le_of_eq (rho5_pow_small (by norm_num) (by norm_num)).symm)
    rw [one_mul] at s1 s2
    exact hle.trans (s2.trans s1)

/-! ## Packed threshold tables -/

/-- Entry `i` of a packed table (40 bits per entry). -/
def qv (Q i : ℕ) : ℕ := Q / 2 ^ (40 * i) % 2 ^ 40

def checkLo (Q : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, i =>
    decide (qv Q i * (rhoAB x).2 ≤ 2 ^ 32 * (rhoAB x).1) &&
      (match l with
        | [] => true
        | _ :: _ => decide (qv Q i ≤ qv Q (i + 1))) && checkLo Q l (i + 1)

theorem qv_le_of_rhoAB {q x : ℕ} (h : q * (rhoAB x).2 ≤ 2 ^ 32 * (rhoAB x).1) :
    (q : ℚ) / 2 ^ 32 ≤ rho5 x := by
  obtain ⟨hb, hle, -⟩ := rhoAB_sound x
  refine le_trans ?_ hle
  have hb' : (0 : ℚ) < (rhoAB x).2 := by exact_mod_cast hb
  rw [div_le_div_iff₀ (by positivity) hb']
  have h' : (q : ℚ) * (rhoAB x).2 ≤ 2 ^ 32 * (rhoAB x).1 := by exact_mod_cast h
  linarith

theorem checkLo_sound (Q : ℕ) : ∀ (l : List ℕ) (i : ℕ), checkLo Q l i = true →
    ∀ a x, x ∈ l.drop a → (qv Q (i + a) : ℚ) / 2 ^ 32 ≤ rho5 x := by
  intro l
  induction l with
  | nil => intro i _ a x hx; simp at hx
  | cons y l ih =>
    intro i h a x hx
    simp only [checkLo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases a with
    | zero =>
      simp only [List.drop_zero, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using qv_le_of_rhoAB h1
      · have := ih (i + 1) h3 0 x (by simpa using hx)
        cases l with
        | nil => simp at hx
        | cons z l =>
          simp only [decide_eq_true_eq] at h2
          have hc : (qv Q i : ℚ) ≤ qv Q (i + 1) := by exact_mod_cast h2
          simp only [Nat.add_zero] at this ⊢
          exact le_trans (by gcongr) this
    | succ a =>
      simp only [List.drop_succ_cons] at hx
      have := ih (i + 1) h3 a x hx
      rw [show i + (a + 1) = i + 1 + a by omega]
      exact this

end CnP
end Erdos883
