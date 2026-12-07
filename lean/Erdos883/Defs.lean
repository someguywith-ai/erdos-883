import Erdos883.Imports2

/-!
# Erdős Problem #883: definitions

* `coprimeAdj`         : adjacency in the coprime graph `G(A)` (distinct, coprime).
* `f n = ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋` : the number of multiples of 2 or 3 in `[1,n]`.
* `HasCycle A k`       : `G(A)` contains a cycle `C_k`, given concretely as an injective
                          map `Fin k → A` whose cyclically consecutive values are coprime.
* `MainConjecture`     : Erdős #883 (Q1) — for every `n`, every `A ⊆ [1,n]` with
                          `|A| > f n`, and every `1 ≤ m ≤ n/6`, `G(A)` contains `C_{2m+1}`.
-/

namespace Erdos883

/-- Adjacency in the coprime graph: two distinct coprime integers. -/
def coprimeAdj (a b : ℕ) : Prop := a ≠ b ∧ Nat.Coprime a b

/-- The coprime graph `G(A)` on a finite set `A ⊆ ℕ`, as a `Finset`-indexed relation. -/
def coprimeGraphAdj (A : Finset ℕ) (a b : ℕ) : Prop := a ∈ A ∧ b ∈ A ∧ coprimeAdj a b

/-- `f n = ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋`. -/
def f (n : ℕ) : ℕ := n / 2 + n / 3 - n / 6

/-- The "units": integers in `[1,n]` coprime to `6`. -/
def units (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun x => Nat.Coprime x 6)

/-- `G(A)` contains a cycle of length `k` (meaningful for `k ≥ 3`): an injective
`c : Fin k → ℕ` with values in `A` and `c i` coprime to `c (i+1 mod k)`. -/
def HasCycle (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ c : Fin k → ℕ, Function.Injective c ∧ (∀ i, c i ∈ A) ∧
    ∀ i : Fin k, Nat.Coprime (c i) (c (finRotate k i))

/-- `A` contains three pairwise coprime (distinct) elements, i.e. a triangle in `G(A)`. -/
def HasTriangle (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c

/-- **Erdős #883, question 1.** Proved as `Erdos883.erdos883` in `Erdos883/Final.lean`. -/
def MainConjecture : Prop :=
  ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1)

/-- The main conjecture restricted to a single value of `m`. -/
def MainConjectureAt (m : ℕ) : Prop :=
  ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    m ≤ n / 6 → HasCycle A (2 * m + 1)

/-- The main conjecture restricted to `n ≤ N`. -/
def MainConjectureUpTo (N : ℕ) : Prop :=
  ∀ n ≤ N, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → f n < A.card →
    ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1)

theorem mainConjecture_iff : MainConjecture ↔ ∀ m, 1 ≤ m → MainConjectureAt m := by
  constructor
  · intro h m hm n A hA hc hmn; exact h n A hA hc m hm hmn
  · intro h n A hA hc m hm hmn; exact h m hm n A hA hc hmn

end Erdos883
