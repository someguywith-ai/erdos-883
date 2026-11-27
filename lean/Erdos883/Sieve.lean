import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Pool counts (Legendre sieve) for criterion C(n), mode P

Agent L4.
-/

namespace Erdos883.Sieve

open Finset

/-! ## 1. Inclusion–exclusion over a finite set of primes -/

lemma prod_insert_dvd_iff {S T : Finset ℕ} {p x : ℕ} (hS : ∀ q ∈ S, q.Prime) (hp : p.Prime)
    (hpS : p ∉ S) (hT : T ⊆ S) :
    (∏ q ∈ insert p T, q) ∣ x ↔ p ∣ x ∧ (∏ q ∈ T, q) ∣ x := by
  have hpT : p ∉ T := fun h => hpS (hT h)
  rw [prod_insert hpT]
  have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
    refine Nat.coprime_prod_right_iff.2 ?_
    intro q hq
    exact (Nat.coprime_primes hp (hS q (hT hq))).2 (fun h => hpT (h ▸ hq))
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
  · rintro ⟨h1, h2⟩
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

/-- Pointwise inclusion–exclusion: the indicator of "no prime of `S` divides `x`". -/
theorem ie_indicator (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (x : ℕ) :
    (if ∀ p ∈ S, ¬ p ∣ x then (1:ℚ) else 0) =
      ∑ T ∈ S.powerset, if (∏ p ∈ T, p) ∣ x then (-1:ℚ) ^ T.card else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp : p.Prime := hS p (mem_insert_self p S)
    rw [sum_powerset_insert hpS]
    have key : ∀ T ∈ S.powerset,
        (if (∏ q ∈ insert p T, q) ∣ x then (-1:ℚ) ^ (insert p T).card else 0) =
          if p ∣ x then -(if (∏ q ∈ T, q) ∣ x then (-1:ℚ) ^ T.card else 0) else 0 := by
      intro T hT
      rw [mem_powerset] at hT
      have hpT : p ∉ T := fun h => hpS (hT h)
      rw [card_insert_of_notMem hpT]
      simp only [prod_insert_dvd_iff hS' hp hpS hT]
      by_cases hpx : p ∣ x <;> by_cases hTx : (∏ q ∈ T, q) ∣ x <;> simp [hpx, hTx, pow_succ]
    rw [sum_congr rfl key, ← ih hS']
    by_cases hpx : p ∣ x
    · have : ¬ ∀ q ∈ insert p S, ¬ q ∣ x := fun h => h p (mem_insert_self p S) hpx
      simp only [this, ite_false, hpx, ite_true, sum_neg_distrib, ← ih hS']
      split_ifs <;> simp
    · have : (∀ q ∈ insert p S, ¬ q ∣ x) ↔ ∀ q ∈ S, ¬ q ∣ x := by
        simp [hpx]
      simp only [this, hpx, ite_false, sum_const_zero, add_zero]


/-- Number of `x ∈ [1,n]` with property `P` and no prime of `S` dividing `x`. -/
def cnt (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (S : Finset ℕ) : ℕ :=
  #{x ∈ Icc 1 n | P x ∧ ∀ p ∈ S, ¬ p ∣ x}

/-- Number of `x ∈ [1,n]` with property `P` and `d ∣ x`. -/
def cntDvd (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (d : ℕ) : ℕ :=
  #{x ∈ Icc 1 n | P x ∧ d ∣ x}

lemma card_filter_eq_sum (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((#{x ∈ s | P x} : ℕ) : ℚ) = ∑ x ∈ s, if P x then (1:ℚ) else 0 := by
  rw [card_filter]; push_cast; rfl

/-- **Core lemma (exact inclusion–exclusion count).** For any finite set `S` of primes and any
class predicate `P`,
`#{x ≤ n : P x, no p ∈ S divides x} = ∑_{T ⊆ S} (-1)^|T| #{x ≤ n : P x, ∏T ∣ x}`.
(With `Q = ∏ S` squarefree this is `∑_{d ∣ Q} μ(d) #{x ≤ n : P x, d ∣ x}`.) -/
theorem ie_count (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (cnt n P S : ℚ) = ∑ T ∈ S.powerset, (-1:ℚ) ^ T.card * (cntDvd n P (∏ p ∈ T, p) : ℚ) := by
  unfold cnt cntDvd
  rw [card_filter_eq_sum]
  simp_rw [card_filter_eq_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have h := ie_indicator S hS x
  by_cases hP : P x
  · simp only [hP, true_and, h]
    apply sum_congr rfl
    intro T _
    split_ifs <;> simp
  · simp [hP]

/-! ## 2. The main term: `∑_{T ⊆ S} (-1)^|T| / ∏T = ∏_{p ∈ S} (1 - 1/p)` -/

/-- `ρ` of a finite set of naturals. -/
def rhoS (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p:ℚ))

theorem alt_sum_inv (S : Finset ℕ) (M : ℚ) :
    ∑ T ∈ S.powerset, (-1:ℚ) ^ T.card * (M / ((∏ p ∈ T, p : ℕ) : ℚ)) = M * rhoS S := by
  unfold rhoS
  induction S using Finset.induction_on generalizing M with
  | empty => simp
  | insert p S hpS ih =>
    rw [sum_powerset_insert hpS, prod_insert hpS]
    have key : ∀ T ∈ S.powerset,
        (-1:ℚ) ^ (insert p T).card * (M / ((∏ q ∈ insert p T, q : ℕ) : ℚ)) =
          (-1:ℚ) ^ T.card * ((-(M / p)) / ((∏ q ∈ T, q : ℕ) : ℚ)) := by
      intro T hT
      rw [mem_powerset] at hT
      have hpT : p ∉ T := fun h => hpS (hT h)
      rw [card_insert_of_notMem hpT, prod_insert hpT, pow_succ]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [sum_congr rfl key, ih, ih]
    ring

/-! ## 3. The alternating-sum error bound -/

/-- If every `g T` (`T ⊆ S`) lies in `[lo, hi]` and `S ≠ ∅`, then
`|∑_{T ⊆ S} (-1)^|T| g T| ≤ (hi - lo) · 2^(|S|-1)`. -/
theorem alt_sum_bound (S : Finset ℕ) (g : Finset ℕ → ℚ) (lo hi : ℚ)
    (hg : ∀ T ⊆ S, lo ≤ g T ∧ g T ≤ hi) (hne : S.Nonempty) :
    |∑ T ∈ S.powerset, (-1:ℚ) ^ T.card * g T| ≤ (hi - lo) * 2 ^ (S.card - 1) := by
  obtain ⟨p, hp⟩ := hne
  set S' := S.erase p with hS'
  have hpS' : p ∉ S' := notMem_erase p S
  have hSeq : S = insert p S' := (insert_erase hp).symm
  have hcard : S.card - 1 = S'.card := by rw [hS', card_erase_of_mem hp]
  rw [hcard]
  rw [hSeq] at hg ⊢
  rw [sum_powerset_insert hpS', ← sum_add_distrib]
  have key : ∀ T ∈ S'.powerset,
      (-1:ℚ) ^ T.card * g T + (-1:ℚ) ^ (insert p T).card * g (insert p T) =
        (-1:ℚ) ^ T.card * (g T - g (insert p T)) := by
    intro T hT
    rw [mem_powerset] at hT
    have hpT : p ∉ T := fun h => hpS' (hT h)
    rw [card_insert_of_notMem hpT, pow_succ]
    ring
  rw [sum_congr rfl key]
  calc |∑ T ∈ S'.powerset, (-1:ℚ) ^ T.card * (g T - g (insert p T))|
      ≤ ∑ T ∈ S'.powerset, |(-1:ℚ) ^ T.card * (g T - g (insert p T))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ S'.powerset, (hi - lo) := by
        apply sum_le_sum
        intro T hT
        rw [mem_powerset] at hT
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
        have h1 := hg T (hT.trans (subset_insert p S'))
        have h2 := hg (insert p T) (insert_subset_insert p hT)
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    _ = (hi - lo) * 2 ^ S'.card := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

/-- Combination: if each `cntDvd n P (∏T) - M/∏T ∈ [lo,hi]` then
`|cnt n P S - M·ρ(S)| ≤ (hi - lo)·2^(|S|-1)` for nonempty `S`. -/
theorem cnt_err_bound (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (M lo hi : ℚ)
    (h : ∀ T ⊆ S, lo ≤ (cntDvd n P (∏ p ∈ T, p) : ℚ) - M / ((∏ p ∈ T, p : ℕ) : ℚ) ∧
      (cntDvd n P (∏ p ∈ T, p) : ℚ) - M / ((∏ p ∈ T, p : ℕ) : ℚ) ≤ hi)
    (hne : S.Nonempty) :
    |(cnt n P S : ℚ) - M * rhoS S| ≤ (hi - lo) * 2 ^ (S.card - 1) := by
  rw [ie_count n P S hS, ← alt_sum_inv S M, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact alt_sum_bound S _ lo hi h hne


/-! ## 4. Counting multiples in `[1,n]` -/

theorem card_dvd (n a : ℕ) : #{x ∈ Icc 1 n | a ∣ x} = n / a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext x; simp; omega
    have hn : n + 1 ∉ Icc 1 n := by simp
    rw [hI, filter_insert, Nat.succ_div]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hm => hn (mem_filter.1 hm).1), ih]
    · rw [ih]; simp

theorem card_dvd_ndvd (n a b : ℕ) (hab : a ∣ b) :
    #{x ∈ Icc 1 n | a ∣ x ∧ ¬ b ∣ x} = n / a - n / b := by
  have h := card_filter_add_card_filter_not (s := {x ∈ Icc 1 n | a ∣ x}) (fun x => b ∣ x)
  rw [filter_filter, filter_filter, card_dvd] at h
  have h2 : {x ∈ Icc 1 n | a ∣ x ∧ b ∣ x} = {x ∈ Icc 1 n | b ∣ x} :=
    filter_congr (fun x _ => ⟨fun h => h.2, fun h => ⟨dvd_trans hab h, h⟩⟩)
  rw [h2, card_dvd] at h
  omega

/-! ## 5. The residue classes, for `d` coprime to 6 -/

/-- Even numbers. -/
def Ev (x : ℕ) : Prop := 2 ∣ x
/-- The class `T = {3 mod 6}`. -/
def Tc (x : ℕ) : Prop := x % 6 = 3
/-- The class `E = {2, 4 mod 6}`. -/
def Ec (x : ℕ) : Prop := x % 6 = 2 ∨ x % 6 = 4
/-- The class `U = {1, 5 mod 6}` (units). -/
def Uc (x : ℕ) : Prop := x % 6 = 1 ∨ x % 6 = 5

instance : DecidablePred Ev := fun x => inferInstanceAs (Decidable (2 ∣ x))
instance : DecidablePred Tc := fun x => inferInstanceAs (Decidable (x % 6 = 3))
instance : DecidablePred Ec := fun x => inferInstanceAs (Decidable (x % 6 = 2 ∨ x % 6 = 4))
instance : DecidablePred Uc := fun x => inferInstanceAs (Decidable (x % 6 = 1 ∨ x % 6 = 5))

lemma cop2 {d : ℕ} (hd : Nat.Coprime d 6) : Nat.Coprime 2 d :=
  (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hd).symm
lemma cop3 {d : ℕ} (hd : Nat.Coprime d 6) : Nat.Coprime 3 d :=
  (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 6) hd).symm

lemma ev_iff {d x : ℕ} (hd : Nat.Coprime d 6) : (Ev x ∧ d ∣ x) ↔ 2 * d ∣ x := by
  unfold Ev
  constructor
  · rintro ⟨h1, h2⟩; exact (cop2 hd).mul_dvd_of_dvd_of_dvd h1 h2
  · intro h; exact ⟨dvd_trans (dvd_mul_right 2 d) h, dvd_trans (dvd_mul_left d 2) h⟩

lemma tc_iff {d x : ℕ} (hd : Nat.Coprime d 6) : (Tc x ∧ d ∣ x) ↔ (3 * d ∣ x ∧ ¬ 6 * d ∣ x) := by
  unfold Tc
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 3 ∣ x := by omega
    refine ⟨(cop3 hd).mul_dvd_of_dvd_of_dvd h3 h2, fun h => ?_⟩
    have : 6 ∣ x := dvd_trans (dvd_mul_right 6 d) h
    omega
  · rintro ⟨h1, h2⟩
    have h3 : 3 ∣ x := dvd_trans (dvd_mul_right 3 d) h1
    have h4 : d ∣ x := dvd_trans (dvd_mul_left d 3) h1
    have h6 : ¬ 6 ∣ x := fun h => h2 (hd.symm.mul_dvd_of_dvd_of_dvd h h4)
    exact ⟨by omega, h4⟩

lemma ec_iff {d x : ℕ} (hd : Nat.Coprime d 6) : (Ec x ∧ d ∣ x) ↔ (2 * d ∣ x ∧ ¬ 6 * d ∣ x) := by
  unfold Ec
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 2 ∣ x := by omega
    refine ⟨(cop2 hd).mul_dvd_of_dvd_of_dvd h3 h2, fun h => ?_⟩
    have : 6 ∣ x := dvd_trans (dvd_mul_right 6 d) h
    omega
  · rintro ⟨h1, h2⟩
    have h3 : 2 ∣ x := dvd_trans (dvd_mul_right 2 d) h1
    have h4 : d ∣ x := dvd_trans (dvd_mul_left d 2) h1
    have h6 : ¬ 6 ∣ x := fun h => h2 (hd.symm.mul_dvd_of_dvd_of_dvd h h4)
    exact ⟨by omega, h4⟩

theorem cntDvd_ev (n d : ℕ) (hd : Nat.Coprime d 6) : cntDvd n Ev d = n / (2 * d) := by
  unfold cntDvd
  rw [filter_congr (fun x _ => ev_iff hd), card_dvd]

theorem cntDvd_tc (n d : ℕ) (hd : Nat.Coprime d 6) :
    cntDvd n Tc d = n / (3 * d) - n / (6 * d) := by
  unfold cntDvd
  rw [filter_congr (fun x _ => tc_iff hd), card_dvd_ndvd n _ _ (by
    exact ⟨2, by ring⟩)]

theorem cntDvd_ec (n d : ℕ) (hd : Nat.Coprime d 6) :
    cntDvd n Ec d = n / (2 * d) - n / (6 * d) := by
  unfold cntDvd
  rw [filter_congr (fun x _ => ec_iff hd), card_dvd_ndvd n _ _ (by
    exact ⟨3, by ring⟩)]


/-! ## 6. Per-divisor errors -/

theorem err_ev (n d : ℕ) (hd : 0 < d) :
    -1 ≤ ((n / (2 * d) : ℕ) : ℚ) - (n / 2 : ℚ) / d ∧
      ((n / (2 * d) : ℕ) : ℚ) - (n / 2 : ℚ) / d ≤ 0 := by
  have hr := Nat.div_add_mod n (2 * d)
  have hrlt := Nat.mod_lt n (show 2 * d > 0 by omega)
  set q := n / (2 * d)
  set r := n % (2 * d)
  have hD : (0:ℚ) < d := by exact_mod_cast hd
  have hn : (n:ℚ) = 2 * d * q + r := by exact_mod_cast hr.symm
  have h1 : (n:ℚ) / 2 / d = q + r / (2 * d) := by rw [hn]; field_simp
  have h2 : (r:ℚ) / (2 * d) < 1 := by
    rw [div_lt_iff₀ (by positivity)]; have : (r:ℚ) < 2 * d := by exact_mod_cast hrlt
    linarith
  have h3 : (0:ℚ) ≤ r / (2 * d) := by positivity
  rw [h1]; constructor <;> linarith

theorem err_tc (n d : ℕ) (hd : 0 < d) :
    -1/2 ≤ ((n / (3 * d) - n / (6 * d) : ℕ) : ℚ) - (n / 6 : ℚ) / d ∧
      ((n / (3 * d) - n / (6 * d) : ℕ) : ℚ) - (n / 6 : ℚ) / d ≤ 1/2 := by
  have hw : n / (6 * d) = n / (3 * d) / 2 := by
    rw [Nat.div_div_eq_div_mul]; ring_nf
  have hr := Nat.div_add_mod n (3 * d)
  have hrlt := Nat.mod_lt n (show 3 * d > 0 by omega)
  set q := n / (3 * d)
  set r := n % (3 * d)
  rw [hw]
  set w := q / 2
  have hs : q = 2 * w + q % 2 := by omega
  have hs2 : q % 2 ≤ 1 := by omega
  rw [Nat.cast_sub (by omega)]
  have hD : (0:ℚ) < d := by exact_mod_cast hd
  have hn : (n:ℚ) = 3 * d * q + r := by exact_mod_cast hr.symm
  have hq' : (q:ℚ) = 2 * w + ((q % 2 : ℕ) : ℚ) := by exact_mod_cast hs
  have hs' : ((q % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hs2
  have hs0 : (0:ℚ) ≤ ((q % 2 : ℕ) : ℚ) := by positivity
  have h1 : (n:ℚ) / 6 / d = q / 2 + r / (6 * d) := by rw [hn]; field_simp; ring
  have h2 : (r:ℚ) / (6 * d) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (r:ℚ) < 3 * d := by exact_mod_cast hrlt
    linarith
  have h3 : (0:ℚ) ≤ r / (6 * d) := by positivity
  rw [h1]; constructor <;> linarith

theorem err_ec (n d : ℕ) (hd : 0 < d) :
    -2/3 ≤ ((n / (2 * d) - n / (6 * d) : ℕ) : ℚ) - (n / 3 : ℚ) / d ∧
      ((n / (2 * d) - n / (6 * d) : ℕ) : ℚ) - (n / 3 : ℚ) / d ≤ 2/3 := by
  have hw : n / (6 * d) = n / (2 * d) / 3 := by
    rw [Nat.div_div_eq_div_mul]; ring_nf
  have hr := Nat.div_add_mod n (2 * d)
  have hrlt := Nat.mod_lt n (show 2 * d > 0 by omega)
  set q := n / (2 * d)
  set r := n % (2 * d)
  rw [hw]
  set w := q / 3
  have hs : q = 3 * w + q % 3 := by omega
  have hs2 : q % 3 ≤ 2 := by omega
  rw [Nat.cast_sub (by omega)]
  have hD : (0:ℚ) < d := by exact_mod_cast hd
  have hn : (n:ℚ) = 2 * d * q + r := by exact_mod_cast hr.symm
  have hq' : (q:ℚ) = 3 * w + ((q % 3 : ℕ) : ℚ) := by exact_mod_cast hs
  have hs' : ((q % 3 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hs2
  have hs0 : (0:ℚ) ≤ ((q % 3 : ℕ) : ℚ) := by positivity
  have h1 : (n:ℚ) / 3 / d = 2 * q / 3 + r / (3 * d) := by rw [hn]; field_simp
  have h2 : (r:ℚ) / (3 * d) < 2 / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (r:ℚ) < 2 * d := by exact_mod_cast hrlt
    linarith
  have h3 : (0:ℚ) ≤ r / (3 * d) := by positivity
  rw [h1]; constructor <;> linarith


/-! ## 7. Primes `≥ 5` of `Q`, `ρ₅`, `ω₅` -/

/-- The primes `p ≥ 5` dividing `Q` (as in `primes5` of crit.c). -/
def P5 (Q : ℕ) : Finset ℕ := Q.primeFactors.filter (fun p => 5 ≤ p)

/-- `ρ₅(Q) = ∏_{p ∣ Q, p ≥ 5 prime} (1 - 1/p)` (crit.c's `rhoAll`). -/
def rho5 (Q : ℕ) : ℚ := rhoS (P5 Q)

/-- `ω₅(Q)` = number of distinct primes `p ≥ 5` dividing `Q`. -/
def omega5 (Q : ℕ) : ℕ := (P5 Q).card

lemma mem_P5 {Q p : ℕ} : p ∈ P5 Q ↔ p.Prime ∧ p ∣ Q ∧ Q ≠ 0 ∧ 5 ≤ p := by
  simp [P5, Nat.mem_primeFactors, and_assoc]

lemma P5_prime {Q : ℕ} : ∀ p ∈ P5 Q, p.Prime := fun _ hp => (mem_P5.1 hp).1

lemma prime_ge5_cop6 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : Nat.Coprime p 6 := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 (show p ∣ 2 * 3 from h) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h3; omega

lemma prod_P5_cop6 {Q : ℕ} {T : Finset ℕ} (hT : T ⊆ P5 Q) : Nat.Coprime (∏ p ∈ T, p) 6 := by
  refine Nat.coprime_prod_left_iff.2 (fun p hp => ?_)
  have := mem_P5.1 (hT hp)
  exact prime_ge5_cop6 this.1 this.2.2.2

lemma prod_P5_pos {Q : ℕ} {T : Finset ℕ} (hT : T ⊆ P5 Q) : 0 < ∏ p ∈ T, p :=
  prod_pos (fun p hp => (P5_prime p (hT hp)).pos)

lemma coprime_iff_P5 {Q x : ℕ} (hQ : Q ≠ 0) (h2 : ¬ (2 ∣ x ∧ 2 ∣ Q)) (h3 : ¬ (3 ∣ x ∧ 3 ∣ Q)) :
    Nat.Coprime x Q ↔ ∀ p ∈ P5 Q, ¬ p ∣ x := by
  constructor
  · intro hc p hp hpx
    have hpQ := (mem_P5.1 hp).2.1
    have hpp := (mem_P5.1 hp).1
    have h1 : p ∣ Nat.gcd x Q := Nat.dvd_gcd hpx hpQ
    rw [hc.gcd_eq_one] at h1
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkx hkQ
    by_cases h5 : 5 ≤ k
    · exact h k (mem_P5.2 ⟨hk, hkQ, hQ, h5⟩) hkx
    · have h2' := hk.two_le
      interval_cases k
      · exact h2 ⟨hkx, hkQ⟩
      · exact h3 ⟨hkx, hkQ⟩
      · exact absurd hk (by decide)

lemma cnt_empty (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    cnt n P ∅ = cntDvd n P 1 := by
  unfold cnt cntDvd
  congr 1
  apply filter_congr
  intro x _
  simp

/-- Generic final assembly for `S = P5 Q`. -/
theorem cnt_P5_bound (n Q : ℕ) (P : ℕ → Prop) [DecidablePred P] (M lo hi B : ℚ)
    (herr : ∀ d, Nat.Coprime d 6 → 0 < d →
      lo ≤ (cntDvd n P d : ℚ) - M / d ∧ (cntDvd n P d : ℚ) - M / d ≤ hi)
    (h1 : |(cntDvd n P 1 : ℚ) - M| ≤ B) (hB1 : hi - lo ≤ 2 * B) :
    |(cnt n P (P5 Q) : ℚ) - M * rho5 Q| ≤ B * 2 ^ (omega5 Q) := by
  unfold rho5 omega5
  rcases (P5 Q).eq_empty_or_nonempty with he | hne
  · rw [he, cnt_empty]
    simpa [rhoS] using h1
  · have h := cnt_err_bound n P (P5 Q) P5_prime M lo hi
      (fun T hT => herr _ (prod_P5_cop6 hT) (prod_P5_pos hT)) hne
    have hc : (P5 Q).card = ((P5 Q).card - 1) + 1 := by
      have := hne.card_pos; omega
    calc _ ≤ (hi - lo) * 2 ^ ((P5 Q).card - 1) := h
      _ ≤ (2 * B) * 2 ^ ((P5 Q).card - 1) := by gcongr
      _ = B * 2 ^ (P5 Q).card := by rw [hc, pow_succ]; simp; ring

/-- Class sets with coprimality to `Q` coincide with `cnt _ _ (P5 Q)` once primes `2, 3` of `Q`
cannot divide class members. -/
lemma card_coprime_eq_cnt (n Q : ℕ) (P : ℕ → Prop) [DecidablePred P] (hQ0 : Q ≠ 0)
    (h2 : ∀ x, P x → ¬ (2 ∣ x ∧ 2 ∣ Q)) (h3 : ∀ x, P x → ¬ (3 ∣ x ∧ 3 ∣ Q)) :
    #{x ∈ Icc 1 n | P x ∧ Nat.Coprime x Q} = cnt n P (P5 Q) := by
  unfold cnt
  congr 1
  apply filter_congr
  intro x _
  constructor
  · rintro ⟨h1, h⟩; exact ⟨h1, (coprime_iff_P5 hQ0 (h2 x h1) (h3 x h1)).1 h⟩
  · rintro ⟨h1, h⟩; exact ⟨h1, (coprime_iff_P5 hQ0 (h2 x h1) (h3 x h1)).2 h⟩

/-! ## 8. The pool error bounds (single modulus `Q`) -/

lemma not2 {Q : ℕ} (hQ : Nat.Coprime Q 6) : ¬ 2 ∣ Q := fun h =>
  absurd (Nat.Coprime.coprime_dvd_left h hQ) (by decide)
lemma not3 {Q : ℕ} (hQ : Nat.Coprime Q 6) : ¬ 3 ∣ Q := fun h =>
  absurd (Nat.Coprime.coprime_dvd_left h hQ) (by decide)

/-- **LEv error.** `Q` coprime to 6:
`|#{x ∈ [1,n] even, gcd(x,Q)=1} - (n/2) ρ₅(Q)| ≤ 2^{ω₅(Q)}/2`. -/
theorem poolEv_err (n Q : ℕ) (hQ0 : Q ≠ 0) (hQ : Nat.Coprime Q 6) :
    |(#{x ∈ Icc 1 n | Ev x ∧ Nat.Coprime x Q} : ℚ) - (n / 2 : ℚ) * rho5 Q|
      ≤ 2 ^ (omega5 Q) / 2 := by
  rw [card_coprime_eq_cnt n Q Ev hQ0 (fun _ _ h => not2 hQ h.2) (fun _ _ h => not3 hQ h.2)]
  have h1 : |(cntDvd n Ev 1 : ℚ) - n / 2| ≤ 1 / 2 := by
    rw [cntDvd_ev n 1 (Nat.coprime_one_left 6)]
    have hr := Nat.div_add_mod n 2
    have hn : (n:ℚ) = 2 * ((n / (2 * 1) : ℕ) : ℚ) + ((n % 2 : ℕ) : ℚ) := by
      rw [show 2 * 1 = 2 from rfl]; exact_mod_cast hr.symm
    have h0 : (0:ℚ) ≤ ((n % 2 : ℕ) : ℚ) := by positivity
    have h1 : ((n % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (by omega : n % 2 ≤ 1)
    rw [abs_le]; constructor <;> linarith
  have := cnt_P5_bound n Q Ev (n / 2) (-1) 0 (1/2)
    (fun d hd hd0 => by rw [cntDvd_ev n d hd]; exact err_ev n d hd0) h1 (by norm_num)
  linarith

/-- **LT error.** `Q` coprime to 6:
`|#{x ∈ [1,n], x ≡ 3 (6), gcd(x,Q)=1} - (n/6) ρ₅(Q)| ≤ 2^{ω₅(Q)}/2`. -/
theorem poolT_err (n Q : ℕ) (hQ0 : Q ≠ 0) (hQ : Nat.Coprime Q 6) :
    |(#{x ∈ Icc 1 n | Tc x ∧ Nat.Coprime x Q} : ℚ) - (n / 6 : ℚ) * rho5 Q|
      ≤ 2 ^ (omega5 Q) / 2 := by
  rw [card_coprime_eq_cnt n Q Tc hQ0 (fun _ _ h => not2 hQ h.2) (fun _ _ h => not3 hQ h.2)]
  have h1 : |(cntDvd n Tc 1 : ℚ) - n / 6| ≤ 1 / 2 := by
    rw [cntDvd_tc n 1 (Nat.coprime_one_left 6)]
    have := err_tc n 1 one_pos
    simp only [Nat.cast_one, div_one] at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have := cnt_P5_bound n Q Tc (n / 6) (-1/2) (1/2) (1/2)
    (fun d hd hd0 => by rw [cntDvd_tc n d hd]; exact err_tc n d hd0) h1 (by norm_num)
  linarith

/-- **LTT/LTU error.** `Q` odd (3 may divide `Q`):
`|#{x ∈ [1,n], x ≡ 2,4 (6), gcd(x,Q)=1} - (n/3) ρ₅(Q)| ≤ (2/3) 2^{ω₅(Q)}`. -/
theorem poolE_err (n Q : ℕ) (hQ0 : Q ≠ 0) (hQ : Nat.Coprime Q 2) :
    |(#{x ∈ Icc 1 n | Ec x ∧ Nat.Coprime x Q} : ℚ) - (n / 3 : ℚ) * rho5 Q|
      ≤ 2 / 3 * 2 ^ (omega5 Q) := by
  rw [card_coprime_eq_cnt n Q Ec hQ0
    (fun _ _ h => absurd (Nat.Coprime.coprime_dvd_left h.2 hQ) (by decide))
    (fun x hx h => by unfold Ec at hx; omega)]
  have h1 : |(cntDvd n Ec 1 : ℚ) - n / 3| ≤ 2 / 3 := by
    rw [cntDvd_ec n 1 (Nat.coprime_one_left 6)]
    have := err_ec n 1 one_pos
    simp only [Nat.cast_one, div_one] at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  exact cnt_P5_bound n Q Ec (n / 3) (-2/3) (2/3) (2/3)
    (fun d hd hd0 => by rw [cntDvd_ec n d hd]; exact err_ec n d hd0) h1 (by norm_num)


/-! ## 9. Units class `U = {1,5 mod 6}` (used by `Y(k)` in mode P) -/

lemma uc_iff {d x : ℕ} (hd : Nat.Coprime d 6) :
    (Uc x ∧ d ∣ x) ↔ ((d ∣ x ∧ ¬ 2 * d ∣ x) ∧ ¬ 3 * d ∣ x) := by
  unfold Uc
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h2, fun h => ?_⟩, fun h => ?_⟩
    · have : 2 ∣ x := dvd_trans (dvd_mul_right 2 d) h
      omega
    · have : 3 ∣ x := dvd_trans (dvd_mul_right 3 d) h
      omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h2' : ¬ 2 ∣ x := fun h => h2 ((cop2 hd).mul_dvd_of_dvd_of_dvd h h1)
    have h3' : ¬ 3 ∣ x := fun h => h3 ((cop3 hd).mul_dvd_of_dvd_of_dvd h h1)
    exact ⟨by omega, h1⟩

theorem cntDvd_uc (n d : ℕ) (hd : Nat.Coprime d 6) :
    cntDvd n Uc d + n / (2 * d) + n / (3 * d) = n / d + n / (6 * d) := by
  unfold cntDvd
  rw [filter_congr (fun x _ => uc_iff hd)]
  have h := card_filter_add_card_filter_not (s := {x ∈ Icc 1 n | d ∣ x ∧ ¬ 2 * d ∣ x})
    (fun x => 3 * d ∣ x)
  rw [filter_filter, filter_filter, card_dvd_ndvd n d (2 * d) (dvd_mul_left d 2)] at h
  have h2 : {x ∈ Icc 1 n | (d ∣ x ∧ ¬ 2 * d ∣ x) ∧ 3 * d ∣ x} =
      {x ∈ Icc 1 n | 3 * d ∣ x ∧ ¬ 6 * d ∣ x} := by
    apply filter_congr
    intro x _
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      refine ⟨h3, fun h6 => h2 (dvd_trans ⟨3, by ring⟩ h6)⟩
    · rintro ⟨h3, h6⟩
      refine ⟨⟨dvd_trans (dvd_mul_left d 3) h3, fun h2 => h6 ?_⟩, h3⟩
      have hc : Nat.Coprime 2 3 := by decide
      have : 2 * d * 3 ∣ x := by
        obtain ⟨a, ha⟩ := h2
        obtain ⟨b, hb⟩ := h3
        -- 2d a = 3d b with d > 0 or d = 0
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp at ha; simp [ha]
        · have hab : 2 * a = 3 * b := by
            have : d * (2 * a) = d * (3 * b) := by rw [← mul_assoc, ← mul_assoc,
              mul_comm d 2, mul_comm d 3, ← ha, ← hb]
            exact Nat.eq_of_mul_eq_mul_left hd0 this
          have h3a : 3 ∣ a := by omega
          obtain ⟨c, hc⟩ := h3a
          exact ⟨c, by rw [ha, hc]; ring⟩
      rwa [show 2 * d * 3 = 6 * d by ring] at this
  rw [h2, card_dvd_ndvd n (3 * d) (6 * d) ⟨2, by ring⟩] at h
  have e1 : n / (6 * d) ≤ n / (3 * d) := by
    rw [show 6 * d = 3 * d * 2 by ring, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
  have e2 : n / (2 * d) ≤ n / d := by
    rw [show 2 * d = d * 2 by ring, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
  omega

theorem err_uc (n d : ℕ) (hd : 0 < d) (c : ℕ)
    (hc : c + n / (2 * d) + n / (3 * d) = n / d + n / (6 * d)) :
    -2/3 ≤ (c : ℚ) - (n / 3 : ℚ) / d ∧ (c : ℚ) - (n / 3 : ℚ) / d ≤ 2/3 := by
  have hr := Nat.div_add_mod n d
  have hrlt := Nat.mod_lt n hd
  have e2 : n / (2 * d) = n / d / 2 := by rw [Nat.div_div_eq_div_mul]; ring_nf
  have e3 : n / (3 * d) = n / d / 3 := by rw [Nat.div_div_eq_div_mul]; ring_nf
  have e6 : n / (6 * d) = n / d / 6 := by rw [Nat.div_div_eq_div_mul]; ring_nf
  rw [e2, e3, e6] at hc
  set m := n / d
  set r := n % d
  have hlo : m ≤ 3 * c + 1 := by omega
  have hhi : 3 * c ≤ m + 2 := by omega
  have hD : (0:ℚ) < d := by exact_mod_cast hd
  have hn : (n:ℚ) = d * m + r := by exact_mod_cast hr.symm
  have hlo' : (m:ℚ) ≤ 3 * c + 1 := by exact_mod_cast hlo
  have hhi' : 3 * (c:ℚ) ≤ m + 2 := by exact_mod_cast hhi
  have h1 : (n:ℚ) / 3 / d = m / 3 + r / (3 * d) := by rw [hn]; field_simp
  have h2 : (r:ℚ) / (3 * d) < 1 / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (r:ℚ) < d := by exact_mod_cast hrlt
    linarith
  have h3 : (0:ℚ) ≤ r / (3 * d) := by positivity
  rw [h1]; constructor <;> linarith

/-- **Units error** (for `Y(k)`): for any `Q ≠ 0`,
`|#{x ∈ [1,n], x ≡ ±1 (6), gcd(x,Q)=1} - (n/3) ρ₅(Q)| ≤ (2/3) 2^{ω₅(Q)}`
(crit.c uses the weaker `2^W`). -/
theorem poolU_err (n Q : ℕ) (hQ0 : Q ≠ 0) :
    |(#{x ∈ Icc 1 n | Uc x ∧ Nat.Coprime x Q} : ℚ) - (n / 3 : ℚ) * rho5 Q|
      ≤ 2 / 3 * 2 ^ (omega5 Q) := by
  rw [card_coprime_eq_cnt n Q Uc hQ0
    (fun x hx h => by unfold Uc at hx; omega) (fun x hx h => by unfold Uc at hx; omega)]
  have h1 : |(cntDvd n Uc 1 : ℚ) - n / 3| ≤ 2 / 3 := by
    have := err_uc n 1 one_pos _ (cntDvd_uc n 1 (Nat.coprime_one_left 6))
    simp only [Nat.cast_one, div_one] at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  exact cnt_P5_bound n Q Uc (n / 3) (-2/3) (2/3) (2/3)
    (fun d hd hd0 => err_uc n d hd0 _ (cntDvd_uc n d hd)) h1 (by norm_num)

/-! ## 10. `ρ₅` and `ω₅` of products -/

lemma rhoS_nonneg (S : Finset ℕ) : 0 ≤ rhoS S := by
  unfold rhoS
  apply prod_nonneg
  intro p _
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  · have : (1:ℚ) ≤ p := by exact_mod_cast h
    rw [sub_nonneg, div_le_one (by linarith)]; exact this

lemma rhoS_le_one (S : Finset ℕ) : rhoS S ≤ 1 := by
  unfold rhoS
  apply prod_le_one₀
  · intro p _
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h]
    · have : (1:ℚ) ≤ p := by exact_mod_cast h
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
  · intro p _
    have : (0:ℚ) ≤ 1 / p := by positivity
    linarith

lemma rho5_nonneg (Q : ℕ) : 0 ≤ rho5 Q := rhoS_nonneg _
lemma rho5_le_one (Q : ℕ) : rho5 Q ≤ 1 := rhoS_le_one _

lemma P5_mul {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) : P5 (u * v) = P5 u ∪ P5 v := by
  unfold P5; rw [Nat.primeFactors_mul hu hv, filter_union]

/-- **`ρ(ab) ≥ ρ(a) ρ(b)`.** -/
theorem rho5_mul_ge {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) : rho5 u * rho5 v ≤ rho5 (u * v) := by
  unfold rho5
  rw [P5_mul hu hv]
  have h := prod_union_inter (s₁ := P5 u) (s₂ := P5 v) (f := fun p : ℕ => (1 - 1 / (p:ℚ)))
  change rhoS (P5 u ∪ P5 v) * rhoS (P5 u ∩ P5 v) = rhoS (P5 u) * rhoS (P5 v) at h
  rw [← h]
  have := rhoS_le_one (P5 u ∩ P5 v)
  have := rhoS_nonneg (P5 u ∪ P5 v)
  nlinarith

/-- `ω₅(ab) ≤ ω₅(a) + ω₅(b)`. -/
theorem omega5_mul_le {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    omega5 (u * v) ≤ omega5 u + omega5 v := by
  unfold omega5; rw [P5_mul hu hv]; exact card_union_le _ _

/-! ## 11. The pool lower bounds in the forms used by crit.c (mode P)

`ra, rb` stand for the `ρ` of the rank-`a`/rank-`b` element (any lower bounds of `ρ₅(u)`,
`ρ₅(v)`), and `W` for any upper bound of `ω₅(u v)` (crit.c: `W2(n)`; for one element `W(n)`). -/

/-- **LEv**: `#{x ≤ n even, gcd(x, uv) = 1} ≥ (n/2) ρ_a ρ_b - 2^{W-1}`. -/
theorem LEv_lower (n u v W : ℕ) (ra rb : ℚ) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : Nat.Coprime u 6) (hv : Nat.Coprime v 6) (hra : 0 ≤ ra ∧ ra ≤ rho5 u)
    (hrb : 0 ≤ rb ∧ rb ≤ rho5 v) (hW : omega5 (u * v) ≤ W) :
    (n / 2 : ℚ) * ra * rb - 2 ^ W / 2 ≤ (#{x ∈ Icc 1 n | Ev x ∧ Nat.Coprime x (u * v)} : ℚ) := by
  have h := poolEv_err n (u * v) (Nat.mul_ne_zero hu0 hv0) (Nat.Coprime.mul_left hu hv)
  rw [abs_le] at h
  have hm := rho5_mul_ge hu0 hv0
  have hp : (2:ℚ) ^ omega5 (u * v) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  have hn : (0:ℚ) ≤ n / 2 := by positivity
  have hab : ra * rb ≤ rho5 u * rho5 v := mul_le_mul hra.2 hrb.2 hrb.1 (rho5_nonneg u)
  have : (n / 2 : ℚ) * (ra * rb) ≤ (n / 2) * rho5 (u * v) :=
    mul_le_mul_of_nonneg_left (hab.trans hm) hn
  nlinarith [h.1]

/-- **LT**: `#{x ≤ n, x ≡ 3 (6), gcd(x, uv) = 1} ≥ (n/6) ρ_a ρ_b - 2^{W-1}`. -/
theorem LT_lower (n u v W : ℕ) (ra rb : ℚ) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : Nat.Coprime u 6) (hv : Nat.Coprime v 6) (hra : 0 ≤ ra ∧ ra ≤ rho5 u)
    (hrb : 0 ≤ rb ∧ rb ≤ rho5 v) (hW : omega5 (u * v) ≤ W) :
    (n / 6 : ℚ) * ra * rb - 2 ^ W / 2 ≤ (#{x ∈ Icc 1 n | Tc x ∧ Nat.Coprime x (u * v)} : ℚ) := by
  have h := poolT_err n (u * v) (Nat.mul_ne_zero hu0 hv0) (Nat.Coprime.mul_left hu hv)
  rw [abs_le] at h
  have hm := rho5_mul_ge hu0 hv0
  have hp : (2:ℚ) ^ omega5 (u * v) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  have hn : (0:ℚ) ≤ n / 6 := by positivity
  have hab : ra * rb ≤ rho5 u * rho5 v := mul_le_mul hra.2 hrb.2 hrb.1 (rho5_nonneg u)
  have : (n / 6 : ℚ) * (ra * rb) ≤ (n / 6) * rho5 (u * v) :=
    mul_le_mul_of_nonneg_left (hab.trans hm) hn
  nlinarith [h.1]

/-- **LTT / LTU**: for odd `u, v` (`τ, τ' ∈ T` or `τ ∈ T, u ∈ U`),
`#{x ∈ E, x ≤ n, gcd(x, uv) = 1} ≥ (n/3) ρ_a ρ_b - (2/3) 2^W`. -/
theorem LE_lower (n u v W : ℕ) (ra rb : ℚ) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : Nat.Coprime u 2) (hv : Nat.Coprime v 2) (hra : 0 ≤ ra ∧ ra ≤ rho5 u)
    (hrb : 0 ≤ rb ∧ rb ≤ rho5 v) (hW : omega5 (u * v) ≤ W) :
    (n / 3 : ℚ) * ra * rb - 2 / 3 * 2 ^ W ≤
      (#{x ∈ Icc 1 n | Ec x ∧ Nat.Coprime x (u * v)} : ℚ) := by
  have h := poolE_err n (u * v) (Nat.mul_ne_zero hu0 hv0) (Nat.Coprime.mul_left hu hv)
  rw [abs_le] at h
  have hm := rho5_mul_ge hu0 hv0
  have hp : (2:ℚ) ^ omega5 (u * v) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  have hn : (0:ℚ) ≤ n / 3 := by positivity
  have hab : ra * rb ≤ rho5 u * rho5 v := mul_le_mul hra.2 hrb.2 hrb.1 (rho5_nonneg u)
  have : (n / 3 : ℚ) * (ra * rb) ≤ (n / 3) * rho5 (u * v) :=
    mul_le_mul_of_nonneg_left (hab.trans hm) hn
  nlinarith [h.1]

/-- Single-unit T count (used by `X(k,r)`): `#{x ≤ n, x ≡ 3 (6), gcd(x,u)=1} ≥ (n/6) ρ_k - 2^{W-1}`. -/
theorem LT1_lower (n u W : ℕ) (rk : ℚ) (hu0 : u ≠ 0) (hu : Nat.Coprime u 6)
    (hrk : rk ≤ rho5 u) (hW : omega5 u ≤ W) :
    (n / 6 : ℚ) * rk - 2 ^ W / 2 ≤ (#{x ∈ Icc 1 n | Tc x ∧ Nat.Coprime x u} : ℚ) := by
  have h := poolT_err n u hu0 hu
  rw [abs_le] at h
  have hp : (2:ℚ) ^ omega5 u ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  have hn : (0:ℚ) ≤ n / 6 := by positivity
  have : (n / 6 : ℚ) * rk ≤ (n / 6) * rho5 u := mul_le_mul_of_nonneg_left hrk hn
  linarith [h.1]

/-- Single-unit U count (used by `Y(k)`): `#{x ≤ n unit, gcd(x,u)=1} ≥ (n/3) ρ_k - 2^W`
(in fact `- (2/3) 2^W`). -/
theorem LU1_lower (n u W : ℕ) (rk : ℚ) (hu0 : u ≠ 0)
    (hrk : rk ≤ rho5 u) (hW : omega5 u ≤ W) :
    (n / 3 : ℚ) * rk - 2 / 3 * 2 ^ W ≤ (#{x ∈ Icc 1 n | Uc x ∧ Nat.Coprime x u} : ℚ) := by
  have h := poolU_err n u hu0
  rw [abs_le] at h
  have hp : (2:ℚ) ^ omega5 u ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  have hn : (0:ℚ) ≤ n / 3 := by positivity
  have : (n / 3 : ℚ) * rk ≤ (n / 3) * rho5 u := mul_le_mul_of_nonneg_left hrk hn
  linarith [h.1]

end Erdos883.Sieve
