import Erdos883.Defs

/-!
# Theorem P (the triangle case `m = 1`)

* `f_add_units`  : `f n + #units(n) = n`, hence `f n = n - #units(n)`.
* `window`       : any 5 of 6 consecutive integers contain 3 pairwise coprime ones
                   (reduction to residues mod 60, then `decide`).
* `theoremP`     : `n ≥ 3`, `A ⊆ [1,n]`, `f n < |A|`  ⟹  `A` has a triangle.
* `mainConjectureAt_one` : the main conjecture holds for `m = 1`.
* `mainConjectureUpTo_eleven` : the main conjecture holds for all `n ≤ 11`.
* `sharp_card`, `sharp_triangleFree` : the multiples of 2 or 3 show `f n` is sharp.
-/

namespace Erdos883

open Finset

/-! ### `f n = n - #units` -/

theorem coprime6_iff (x : ℕ) : Nat.Coprime x 6 ↔ Nat.Coprime (x % 6) 6 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm x 6, Nat.gcd_rec 6 x]

theorem f_succ (n : ℕ) : f (n + 1) = f n + if Nat.Coprime (n + 1) 6 then 0 else 1 := by
  have key := coprime6_iff (n + 1)
  have h6 : (n + 1) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  unfold f
  by_cases h : Nat.Coprime (n + 1) 6
  · rw [if_pos h]
    rw [key] at h
    generalize hr : (n + 1) % 6 = r at h h6
    interval_cases r <;> first | omega | exact absurd h (by decide)
  · rw [if_neg h]
    rw [key] at h
    generalize hr : (n + 1) % 6 = r at h h6
    interval_cases r <;> first | omega | exact absurd h (by decide)

theorem Icc_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

theorem units_card_succ (n : ℕ) :
    (units (n + 1)).card = (units n).card + if Nat.Coprime (n + 1) 6 then 1 else 0 := by
  unfold units
  rw [Icc_succ, Finset.filter_insert]
  have hnot : n + 1 ∉ (Finset.Icc 1 n).filter (fun x => Nat.Coprime x 6) := by
    simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hnot]
  · rfl

theorem f_add_units (n : ℕ) : f n + (units n).card = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [f_succ, units_card_succ]
    split_ifs <;> omega

theorem f_eq_sub_units (n : ℕ) : f n = n - (units n).card := by
  have := f_add_units n; omega

theorem f_add_six (n : ℕ) : f (n + 6) = f n + 4 := by
  unfold f; omega

/-! ### Window Lemma -/

/-- The gcd of two elements of a window of six consecutive integers depends only on the
base point modulo 60 (all differences are at most 5, and `1,…,5` divide 60). -/
theorem gcd_shift (x i j : ℕ) (hij : i < j) (hj : j ≤ i + 5) :
    Nat.gcd (x + i) (x + j) = Nat.gcd (x % 60 + i) (x % 60 + j) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have hd0 : 0 < d := by omega
  have hd5 : d ≤ 5 := by omega
  have hd : d ∣ 60 := by interval_cases d <;> norm_num
  rw [show x + (i + d) = (x + i) + d by omega, show x % 60 + (i + d) = (x % 60 + i) + d by omega,
    Nat.gcd_self_add_right, Nat.gcd_self_add_right,
    Nat.gcd_comm (x + i), Nat.gcd_comm (x % 60 + i), Nat.gcd_rec d, Nat.gcd_rec d]
  congr 1
  rw [Nat.add_mod, Nat.add_mod (x % 60), Nat.mod_mod_of_dvd _ hd]

/-- Finite check: for every residue `r < 60` and every removed position `k < 6`, the
remaining five elements of `{r,…,r+5}` contain a pairwise coprime triple. -/
theorem window_residue : ∀ r < 60, ∀ k < 6, ∃ i < 6, ∃ j < 6, ∃ l < 6,
    i < j ∧ j < l ∧ i ≠ k ∧ j ≠ k ∧ l ≠ k ∧
    Nat.Coprime (r + i) (r + j) ∧ Nat.Coprime (r + i) (r + l) ∧
    Nat.Coprime (r + j) (r + l) := by
  decide

theorem coprime_shift {x i j : ℕ} (hij : i < j) (hj : j ≤ i + 5)
    (h : Nat.Coprime (x % 60 + i) (x % 60 + j)) : Nat.Coprime (x + i) (x + j) := by
  unfold Nat.Coprime at *; rw [gcd_shift x i j hij hj]; exact h

theorem HasTriangle.mono {A B : Finset ℕ} (hAB : A ⊆ B) (h : HasTriangle A) :
    HasTriangle B := by
  obtain ⟨a, ha, b, hb, c, hc, rest⟩ := h
  exact ⟨a, hAB ha, b, hAB hb, c, hAB hc, rest⟩

/-- **Window Lemma.** Any 5 of 6 consecutive integers contain 3 pairwise coprime ones. -/
theorem window (x : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.Icc x (x + 5)) (hc : 5 ≤ B.card) :
    HasTriangle B := by
  -- find a position `k` such that all other positions of the window lie in `B`
  obtain ⟨k, hk6, hk⟩ : ∃ k < 6, ∀ i < 6, i ≠ k → x + i ∈ B := by
    by_cases hall : ∀ i < 6, x + i ∈ B
    · exact ⟨0, by norm_num, fun i hi _ => hall i hi⟩
    · push Not at hall
      obtain ⟨k, hk6, hkB⟩ := hall
      refine ⟨k, hk6, fun i hi hik => ?_⟩
      by_contra hiB
      have hsub : B ⊆ ((Finset.Icc x (x + 5)).erase (x + k)).erase (x + i) := by
        intro y hy
        simp only [Finset.mem_erase]
        refine ⟨?_, ?_, hB hy⟩
        · rintro rfl; exact hiB hy
        · rintro rfl; exact hkB hy
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Nat.card_Icc] at hcard
      · omega
      · simp; omega
      · simp; omega
  obtain ⟨i, hi, j, hj, l, hl, hij, hjl, hik, hjk, hlk, h1, h2, h3⟩ :=
    window_residue (x % 60) (Nat.mod_lt _ (by norm_num)) k hk6
  exact ⟨x + i, hk i hi hik, x + j, hk j hj hjk, x + l, hk l hl hlk,
    by omega, by omega, by omega,
    coprime_shift hij (by omega) h1, coprime_shift (by omega) (by omega) h2,
    coprime_shift hjl (by omega) h3⟩

/-! ### Theorem P -/

set_option maxRecDepth 100000 in
/-- Base cases `3 ≤ s ≤ 8`, checked by `decide` over all subsets. -/
theorem base_case (s : ℕ) (hs : s ∈ Finset.Icc 3 8) :
    ∀ A ∈ (Finset.Icc 1 s).powerset, f s < A.card → HasTriangle A := by
  unfold HasTriangle
  revert s
  decide +kernel

/-- **Theorem P.** For `n ≥ 3` and `A ⊆ [1,n]` with `|A| > f n`, `A` contains three
pairwise coprime elements. -/
theorem theoremP : ∀ n, 3 ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    HasTriangle A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn A hA hc
  by_cases hn8 : n ≤ 8
  · exact base_case n (Finset.mem_Icc.2 ⟨hn, hn8⟩) A (Finset.mem_powerset.2 hA) hc
  · push Not at hn8
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun a => n - 5 ≤ a)
    by_cases hW : 5 ≤ (A.filter (fun a => n - 5 ≤ a)).card
    · refine HasTriangle.mono (Finset.filter_subset _ _) (window (n - 5) _ ?_ hW)
      intro a ha
      rw [Finset.mem_filter] at ha
      have := hA ha.1
      rw [Finset.mem_Icc] at this ⊢
      omega
    · have hA' : A.filter (fun a => ¬ n - 5 ≤ a) ⊆ Finset.Icc 1 (n - 6) := by
        intro a ha
        rw [Finset.mem_filter] at ha
        have := hA ha.1
        rw [Finset.mem_Icc] at this ⊢
        omega
      have hf : f n = f (n - 6) + 4 := by
        have := f_add_six (n - 6)
        rwa [show n - 6 + 6 = n by omega] at this
      exact HasTriangle.mono (Finset.filter_subset _ _)
        (ih (n - 6) (by omega) (by omega) _ hA' (by omega))

/-! ### Consequences for the main conjecture -/

theorem hasCycle_three_of_hasTriangle {A : Finset ℕ} (h : HasTriangle A) : HasCycle A 3 := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h1, h2, h3⟩ := h
  refine ⟨![a, b, c], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; omega)
  · intro i; fin_cases i <;> simp [ha, hb, hc]
  · intro i
    have e0 : finRotate 3 0 = 1 := by decide
    have e1 : finRotate 3 1 = 2 := by decide
    have e2 : finRotate 3 2 = 0 := by decide
    fin_cases i
    · simp only [Fin.zero_eta, e0]; simpa using h1
    · simp only [Fin.mk_one, e1]; simpa using h3
    · show Nat.Coprime (![a, b, c] 2) (![a, b, c] (finRotate 3 2))
      rw [e2]; simpa using h2.symm

/-- **The main conjecture holds for `m = 1`.** -/
theorem mainConjectureAt_one : MainConjectureAt 1 := by
  intro n A hA hc hn
  exact hasCycle_three_of_hasTriangle (theoremP n (by omega) A hA hc)

/-- **The main conjecture holds for all `n ≤ 11`** (there `m ≤ n/6 ≤ 1`). -/
theorem mainConjectureUpTo_eleven : MainConjectureUpTo 11 := by
  intro n hn A hA hc m hm hmn
  have : m = 1 := by omega
  subst this
  exact mainConjectureAt_one n A hA hc hmn

/-! ### Sharpness -/

/-- The multiples of 2 or 3 in `[1,n]`. -/
def mult23 (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun x => ¬ Nat.Coprime x 6)

theorem sharp_card (n : ℕ) : (mult23 n).card = f n := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
    (fun x => Nat.Coprime x 6)
  have h2 := f_add_units n
  rw [Nat.card_Icc] at h1
  unfold mult23; unfold units at h2
  omega

theorem not_coprime6_iff (x : ℕ) : ¬ Nat.Coprime x 6 ↔ 2 ∣ x ∨ 3 ∣ x := by
  rw [coprime6_iff, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have h6 : x % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h2 : x % 2 = x % 6 % 2 := by omega
  have h3 : x % 3 = x % 6 % 3 := by omega
  rw [h2, h3]
  generalize x % 6 = r at h6 ⊢
  interval_cases r <;> decide

theorem dvd_one_of_coprime {p u v : ℕ} (hu : p ∣ u) (hv : p ∣ v) (h : Nat.Coprime u v) :
    p = 1 := by
  apply Nat.dvd_one.1
  rw [← Nat.Coprime.gcd_eq_one h]
  exact Nat.dvd_gcd hu hv

/-- The multiples of 2 or 3 contain no triangle, so the bound `f n` is sharp. -/
theorem sharp_triangleFree (n : ℕ) : ¬ HasTriangle (mult23 n) := by
  rintro ⟨a, ha, b, hb, c, hc, -, -, -, h1, h2, h3⟩
  simp only [mult23, Finset.mem_filter, not_coprime6_iff] at ha hb hc
  rcases ha.2 with ha | ha <;> rcases hb.2 with hb | hb <;> rcases hc.2 with hc | hc
  all_goals first
    | exact absurd (dvd_one_of_coprime ha hb h1) (by norm_num)
    | exact absurd (dvd_one_of_coprime ha hc h2) (by norm_num)
    | exact absurd (dvd_one_of_coprime hb hc h3) (by norm_num)

end Erdos883
