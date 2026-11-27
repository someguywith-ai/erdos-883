import Erdos883.CnMain
open Erdos883

-- f values (multiples of 2 or 3 in [1,n])
example : f 6 = 4 ∧ f 7 = 4 ∧ f 12 = 8 ∧ f 600 = 400 ∧ f 599 = 399 := by decide
example : ∀ n ≤ 60, f n = ((Finset.Icc 1 n).filter (fun x => 2 ∣ x ∨ 3 ∣ x)).card := by decide +kernel

-- finRotate closes the cycle
example : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide

-- positive: a genuine triangle
example : HasCycle {1, 2, 3} 3 :=
  ⟨![1, 2, 3], by decide, by decide, by decide⟩

-- injectivity matters: {1} has no 3-cycle (constant map 1 would otherwise work)
example : ¬ HasCycle {1} 3 := by
  rintro ⟨c, hinj, hmem, -⟩
  have h0 := hmem 0; have h1 := hmem 1
  simp at h0 h1
  exact absurd (hinj (h0.trans h1.symm)) (by decide)

-- the sharp set {2,3,4,6} (|A| = f 6) has no triangle: so strict `<` is essential
theorem noTri : ¬ HasCycle {2, 3, 4, 6} 3 := by
  rintro ⟨c, hinj, hmem, hcop⟩
  have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2
  have c0 := hcop 0; have c1 := hcop 1; have c2 := hcop 2
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  rw [r0] at c0; rw [r1] at c1; rw [r2] at c2
  have d01 : c 0 ≠ c 1 := fun h => absurd (hinj h) (by decide)
  have d12 : c 1 ≠ c 2 := fun h => absurd (hinj h) (by decide)
  have d02 : c 0 ≠ c 2 := fun h => absurd (hinj h) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  rcases h0 with h0|h0|h0|h0 <;> rcases h1 with h1|h1|h1|h1 <;> rcases h2 with h2|h2|h2|h2 <;>
    simp only [h0, h1, h2] at c0 c1 c2 d01 d12 d02 <;> revert c0 c1 c2 d01 d12 d02 <;> decide

-- weakening `f n < |A|` to `f n ≤ |A|` makes the statement FALSE (n = 6, m = 1)
example : ¬ (∀ n ≤ 6, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n ≤ A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1)) := by
  intro h
  exact noTri (h 6 le_rfl {2, 3, 4, 6} (by decide) (by decide) 1 le_rfl (by decide))

-- non-vacuity: hypotheses are satisfiable; the theorem yields concrete cycles
example : HasCycle ({1, 2, 3, 4, 6, 8, 9, 10, 12} : Finset ℕ) 5 :=
  Cn.mainConjectureUpTo_600 12 (by decide) _ (by decide) (by decide) 2 (by decide) (by decide)
example : HasCycle (Finset.Icc 1 600) 201 :=
  Cn.mainConjectureUpTo_600 600 le_rfl _ (subset_refl _) (by rw [Nat.card_Icc]; decide) 100 (by decide) (by decide)
-- m = 101 at n = 600 is out of range (cannot be obtained): 101 ≤ 600/6 is false
example : ¬ (101 ≤ 600 / 6) := by decide
-- top m at n = 600: the 6 | n new-m case
example (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 600) (hc : 400 < A.card) : HasCycle A 201 :=
  Cn.mainConjectureUpTo_600 600 le_rfl A hA (by simpa [f] using hc) 100 (by decide) (by decide)
