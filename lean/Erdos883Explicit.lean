import Erdos883.Final
theorem erdos883_explicit :
    ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → n / 2 + n / 3 - n / 6 < A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 →
      ∃ c : Fin (2 * m + 1) → ℕ, Function.Injective c ∧ (∀ i, c i ∈ A) ∧
        ∀ i : Fin (2 * m + 1), Nat.Coprime (c i) (c (finRotate (2 * m + 1) i)) :=
  Erdos883.erdos883
#print axioms erdos883_explicit
