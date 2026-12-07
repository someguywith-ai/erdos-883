import Erdos883.Final

theorem erdos883_explicit :
    ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → n / 2 + n / 3 - n / 6 < A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 →
      ∃ c : Fin (2 * m + 1) → ℕ, Function.Injective c ∧ (∀ i, c i ∈ A) ∧
        ∀ i : Fin (2 * m + 1), Nat.Coprime (c i) (c (finRotate (2 * m + 1) i)) :=
  Erdos883.erdos883
#print axioms erdos883_explicit

open Erdos883 in
#check @erdos883
#print axioms Erdos883.erdos883
#print axioms erdos883_explicit

set_option pp.all true in
#print Erdos883.MainConjecture
set_option pp.all true in
#print Erdos883.HasCycle
set_option pp.all true in
#print Erdos883.f
set_option pp.all true in
#check @erdos883_explicit

-- name resolution of the constants used
#check @Nat.Coprime
#print Nat.Coprime
#check @Finset.Icc
#check @finRotate
#check @Finset.card
#print Nat.instDiv
-- Do the statements literally coincide with the type of the theorem?
example : Erdos883.MainConjecture = (∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → n / 2 + n / 3 - n / 6 < A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 →
      ∃ c : Fin (2 * m + 1) → ℕ, Function.Injective c ∧ (∀ i, c i ∈ A) ∧
        ∀ i : Fin (2 * m + 1), Nat.Coprime (c i) (c (finRotate (2 * m + 1) i))) := rfl
-- finRotate sanity
example : (finRotate 3 0 : Fin 3) = 1 := by decide
example : (finRotate 3 2 : Fin 3) = 0 := by decide
example : Erdos883.f 12 = 8 := by decide
example : Erdos883.f 7 = 4 := by decide
-- HasCycle specialised check: {1,2,3} has a triangle
example : Erdos883.HasCycle {1,2,3} 3 := ⟨![1,2,3], by decide, by decide, by decide⟩
-- an odd-cycle free set: evens {2,4,6} do not have C_3
example : ¬ Erdos883.HasCycle {2,4,6} 3 := by
  rintro ⟨c, hinj, hA, hcop⟩
  have h0 := hcop 0
  have a0 := hA 0; have a1 := hA 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at a0 a1
  have : finRotate 3 0 = 1 := by decide
  rw [this] at h0
  rcases a0 with h|h|h <;> rcases a1 with h'|h'|h' <;> rw [h, h'] at h0 <;> revert h0 <;> decide
-- check that the names in Erdos883 namespace don't shadow core names
open Erdos883 in
#check (Nat.Coprime : ℕ → ℕ → Prop)
