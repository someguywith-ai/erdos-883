import Erdos883.AsymReduce

/-!
# The infinite plateau `n ≥ 7,159,295` (L14)

`plateauTail_holds : PlateauTail`: for every `n ≥ N_T = 7,159,295` and all `1 ≤ a, b ≤ n`,
`2^{ω₅(ab)} · N_T ≤ 2048 n` and `(2^{max(5, ω₅(a))} + 2) · N_T ≤ 66 n` (P1's `e* = 2048`,
`THR* = 66`). Proof: a product of `w ≥ m` distinct primes `≥ 5` is at least
`(∏_{i<m} L i) · 5^{w-m}` (`m ≤ 12`), with `m = 12` resp. `m = 7`.

Used by `plateauCover_holds` (`AsymMain.lean`).
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve

/-- A set of `m ≤ 12` primes `≥ 5` has product `≥ ∏_{i<m} L i`. -/
lemma prod_ge_Lprod {C : Finset ℕ} {m : ℕ} (hm : m ≤ K) (hC : ∀ p ∈ C, p.Prime ∧ 5 ≤ p)
    (hcard : C.card = m) : ∏ i ∈ range m, L i ≤ ∏ p ∈ C, p := by
  have hP : ∀ p ∈ C ∪ ∅, p.Prime ∧ 5 ≤ p := by
    intro p hp; rw [union_empty] at hp; exact hC p hp
  obtain ⟨I, hI, h1, h2⟩ := split_exists m hm C ∅ (disjoint_empty_right C) hP
    (by rw [union_empty, hcard])
  have hrest : range m \ I = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
    have him : i < m := mem_range.1 (mem_sdiff.1 hi).1
    have h2' : ∏ j ∈ range m \ I, L j ≤ 1 := by simpa using h2
    have : L i ∣ ∏ j ∈ range m \ I, L j := dvd_prod_of_mem L hi
    have hpos : 0 < ∏ j ∈ range m \ I, L j :=
      prod_pos (fun j hj => by
        have := L_ge_two j (by have := mem_range.1 (mem_sdiff.1 hj).1; omega); omega)
    have := Nat.le_of_dvd hpos this
    have := L_ge_two i (by omega)
    omega
  have hIeq : I = range m := by
    apply Subset.antisymm hI
    intro i hi
    by_contra hiI
    have : i ∈ range m \ I := mem_sdiff.2 ⟨hi, hiI⟩
    rw [hrest] at this; simp at this
  rw [hIeq] at h1
  exact h1

/-- A set of `w ≥ m` primes `≥ 5` (`m ≤ 12`) has product `≥ (∏_{i<m} L i) · 5^{w-m}`. -/
lemma prod_ge_Lprod_pow {S : Finset ℕ} {m : ℕ} (hm : m ≤ K) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hmS : m ≤ S.card) : (∏ i ∈ range m, L i) * 5 ^ (S.card - m) ≤ ∏ p ∈ S, p := by
  obtain ⟨C, hCS, hCc⟩ := exists_subset_card_eq hmS
  rw [← prod_sdiff hCS, mul_comm (∏ x ∈ S \ C, x)]
  apply Nat.mul_le_mul (prod_ge_Lprod hm (fun p hp => hS p (hCS hp)) hCc)
  have hc : (S \ C).card = S.card - m := by rw [card_sdiff_of_subset hCS, hCc]
  rw [← hc]
  calc 5 ^ (S \ C).card = ∏ _p ∈ S \ C, 5 := by rw [prod_const]
    _ ≤ ∏ p ∈ S \ C, p := prod_le_prod' (fun p hp => (hS p (mem_sdiff.1 hp).1).2)

lemma P5_prime5 (x : ℕ) : ∀ p ∈ P5 x, p.Prime ∧ 5 ≤ p :=
  fun p hp => ⟨(mem_P5.1 hp).1, (mem_P5.1 hp).2.2.2⟩

lemma L12 : ∏ i ∈ range 12, L i = 2180460221945005 := by decide +kernel
lemma L7 : ∏ i ∈ range 7, L i = 37182145 := by decide +kernel

lemma grow12 : ∀ d : ℕ, 4 ^ (d + 1) * 7159295 ^ 2 ≤ 2180460221945005 * 5 ^ d := by
  intro d
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc 4 ^ (d + 1 + 1) * 7159295 ^ 2 = 4 * (4 ^ (d + 1) * 7159295 ^ 2) := by ring
      _ ≤ 4 * (2180460221945005 * 5 ^ d) := Nat.mul_le_mul_left 4 ih
      _ ≤ 2180460221945005 * 5 ^ (d + 1) := by
          rw [pow_succ]; nlinarith [Nat.zero_le (5 ^ d)]

lemma grow7 : ∀ d : ℕ, (2 ^ (d + 7) + 2) * 7159295 ≤ 66 * (37182145 * 5 ^ d) := by
  intro d
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc (2 ^ (d + 1 + 7) + 2) * 7159295 ≤ 2 * ((2 ^ (d + 7) + 2) * 7159295) := by
          rw [show d + 1 + 7 = (d + 7) + 1 by ring, pow_succ]; nlinarith
      _ ≤ 2 * (66 * (37182145 * 5 ^ d)) := Nat.mul_le_mul_left 2 ih
      _ ≤ 66 * (37182145 * 5 ^ (d + 1)) := by
          rw [pow_succ]; nlinarith [Nat.zero_le (5 ^ d)]

theorem plateauTail_holds : PlateauTail := by
  intro n hn
  have hnq : (7159295 : ℚ) ≤ n := by exact_mod_cast hn
  constructor
  · intro a b ha hb han hbn
    by_cases hw : omega5 (a * b) ≤ 11
    · have : (2:ℚ) ^ omega5 (a * b) ≤ 2048 := by
        calc (2:ℚ) ^ omega5 (a * b) ≤ 2 ^ 11 := pow_le_pow_right₀ (by norm_num) hw
          _ = 2048 := by norm_num
      push_cast
      nlinarith [pow_pos (by norm_num : (0:ℚ) < 2) (omega5 (a * b))]
    · push Not at hw
      have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have hprod := prod_P5_le hab0 (subset_refl (P5 (a * b)))
      have hlow := prod_ge_Lprod_pow (S := P5 (a * b)) (m := 12) (by decide) (P5_prime5 _)
        (by show 12 ≤ omega5 (a * b); omega)
      rw [L12] at hlow
      have hab : a * b ≤ n * n := Nat.mul_le_mul han hbn
      -- n^2 ≥ P12 * 5^(w-12) ≥ 4^(w-11) N_T^2
      set w := omega5 (a * b) with hwdef
      have hg := grow12 (w - 12)
      have hcard : (P5 (a * b)).card = w := rfl
      rw [hcard] at hlow
      have key : 4 ^ (w - 11) * 7159295 ^ 2 ≤ n * n := by
        have : w - 12 + 1 = w - 11 := by omega
        rw [this] at hg
        linarith
      -- hence 2^(w-11) * N_T ≤ n
      have key2 : 2 ^ (w - 11) * 7159295 ≤ n := by
        by_contra hlt
        push Not at hlt
        have : n * n < (2 ^ (w - 11) * 7159295) * (2 ^ (w - 11) * 7159295) :=
          Nat.mul_self_lt_mul_self hlt
        have e : (2 ^ (w - 11) * 7159295) * (2 ^ (w - 11) * 7159295) = 4 ^ (w - 11) * 7159295 ^ 2 := by
          rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (w - 11), pow_mul]; ring
        omega
      have e2 : (2:ℕ) ^ w = 2 ^ (w - 11) * 2048 := by
        rw [show (2048:ℕ) = 2 ^ 11 by norm_num, ← pow_add]; congr 1; omega
      have : 2 ^ w * 7159295 ≤ 2048 * n := by rw [e2]; nlinarith
      exact_mod_cast this
  · intro a ha han
    by_cases hw : omega5 a ≤ 6
    · have : max 5 (omega5 a) ≤ 6 := max_le (by norm_num) hw
      have : (2:ℚ) ^ max 5 (omega5 a) ≤ 64 := by
        calc (2:ℚ) ^ max 5 (omega5 a) ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) this
          _ = 64 := by norm_num
      push_cast
      nlinarith
    · push Not at hw
      have hprod := prod_P5_le ha (subset_refl (P5 a))
      have hlow := prod_ge_Lprod_pow (S := P5 a) (m := 7) (by decide) (P5_prime5 _)
        (by show 7 ≤ omega5 a; omega)
      rw [L7] at hlow
      set w := omega5 a with hwdef
      have hcard : (P5 a).card = w := rfl
      rw [hcard] at hlow
      have hg := grow7 (w - 7)
      have e7 : w - 7 + 7 = w := by omega
      rw [e7] at hg
      have hmax : max 5 w = w := max_eq_right (by omega)
      rw [hmax]
      have : (2 ^ w + 2) * 7159295 ≤ 66 * n := by
        calc (2 ^ w + 2) * 7159295 ≤ 66 * (37182145 * 5 ^ (w - 7)) := hg
          _ ≤ 66 * n := Nat.mul_le_mul_left 66 (hlow.trans (hprod.trans han))
      exact_mod_cast this

end Erdos883.Asym
