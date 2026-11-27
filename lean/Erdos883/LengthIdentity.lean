import Erdos883.Defs

/-!
# The exact length identity (manuscript Lemma `lem:length`)

Residue classes mod 6: `E = {2,4}`, `T = {3}`, `S = {0}`, `U = {1,5}`.
For a cyclic sequence `c : Fin k → ℕ` with cyclically consecutive entries coprime
(in particular for every cycle of `G(A)`; injectivity is not needed), let
`t = #{i | c i ∈ T}`, `j = #{i | c i ∈ U}`, `eTU` = number of consecutive pairs with one
end in `T` and the other in `U`, `eUU` = number of consecutive pairs with both ends in `U`. Then

  `k + eTU + eUU = 2 t + 2 j`     (i.e. `|C| = 2t + 2j - eTU - eUU`),

and consequently `k` is odd iff `eTU + eUU` is odd.
-/

namespace Erdos883

open Finset

/-- Class `T`: `x ≡ 3 (mod 6)`. -/
def IsT (x : ℕ) : Prop := x % 6 = 3
/-- Class `U`: `x ≡ 1, 5 (mod 6)` (the units). -/
def IsU (x : ℕ) : Prop := x % 6 = 1 ∨ x % 6 = 5

instance : DecidablePred IsT := fun x => by unfold IsT; infer_instance
instance : DecidablePred IsU := fun x => by unfold IsU; infer_instance

/-- An edge of type `TU` (either orientation). -/
def IsTU (a b : ℕ) : Prop := (IsT a ∧ IsU b) ∨ (IsU a ∧ IsT b)
/-- An edge of type `UU`. -/
def IsUU (a b : ℕ) : Prop := IsU a ∧ IsU b

instance (a b : ℕ) : Decidable (IsTU a b) := by unfold IsTU; infer_instance
instance (a b : ℕ) : Decidable (IsUU a b) := by unfold IsUU; infer_instance

section
variable {k : ℕ} (c : Fin k → ℕ)

def tCount : ℕ := (univ.filter fun i => IsT (c i)).card
def jCount : ℕ := (univ.filter fun i => IsU (c i)).card
def eTU : ℕ := (univ.filter fun i => IsTU (c i) (c (finRotate k i))).card
def eUU : ℕ := (univ.filter fun i => IsUU (c i) (c (finRotate k i))).card
end

/-- Per-edge accounting: for coprime `a, b`, the number of endpoints in `T ∪ U` equals
`1 + [TU edge] + [UU edge]`. -/
theorem edge_count (a b : ℕ) (h : Nat.Coprime a b) :
    ((if IsT a then 1 else 0) + (if IsU a then 1 else 0) +
      (if IsT b then 1 else 0) + (if IsU b then 1 else 0) : ℕ) =
      1 + (if IsTU a b then 1 else 0) + (if IsUU a b then 1 else 0) := by
  have h2 : ¬ (a % 6 % 2 = 0 ∧ b % 6 % 2 = 0) := by
    rintro ⟨ha, hb⟩
    have : (2 : ℕ) = 1 := Nat.dvd_one.1 (by
      rw [← Nat.Coprime.gcd_eq_one h]
      exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
    omega
  have h3 : ¬ (a % 6 % 3 = 0 ∧ b % 6 % 3 = 0) := by
    rintro ⟨ha, hb⟩
    have : (3 : ℕ) = 1 := Nat.dvd_one.1 (by
      rw [← Nat.Coprime.gcd_eq_one h]
      exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
    omega
  unfold IsTU IsUU IsT IsU
  rcases (by omega : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5)
    with ha | ha | ha | ha | ha | ha <;>
  rcases (by omega : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5)
    with hb | hb | hb | hb | hb | hb <;>
  simp only [ha, hb] at h2 h3 ⊢ <;>
  first | decide | (exfalso; revert h2; decide) | (exfalso; revert h3; decide)

/-- **Exact length identity**: `k + eTU + eUU = 2 t + 2 j`. -/
theorem length_identity {k : ℕ} (c : Fin k → ℕ)
    (hc : ∀ i : Fin k, Nat.Coprime (c i) (c (finRotate k i))) :
    k + eTU c + eUU c = 2 * tCount c + 2 * jCount c := by
  unfold eTU eUU tCount jCount
  simp only [Finset.card_filter]
  have hrot : ∀ g : ℕ → ℕ, (∑ i : Fin k, g (c (finRotate k i))) = ∑ i : Fin k, g (c i) :=
    fun g => Equiv.sum_comp (finRotate k) (fun i => g (c i))
  have hsum : (∑ i : Fin k, ((if IsT (c i) then 1 else 0) + (if IsU (c i) then 1 else 0) +
      (if IsT (c (finRotate k i)) then 1 else 0) + (if IsU (c (finRotate k i)) then 1 else 0)))
      = ∑ i : Fin k, (1 + (if IsTU (c i) (c (finRotate k i)) then 1 else 0) +
        (if IsUU (c i) (c (finRotate k i)) then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _ => edge_count _ _ (hc i))
  have hk : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
  simp only [Finset.sum_add_distrib] at hsum
  rw [hk] at hsum
  rw [hrot (fun x => if IsT x then 1 else 0), hrot (fun x => if IsU x then 1 else 0)] at hsum
  omega

/-- **Parity corollary**: a cycle is odd iff it has an odd number of `TU`/`UU` edges. -/
theorem odd_iff_defects {k : ℕ} (c : Fin k → ℕ)
    (hc : ∀ i : Fin k, Nat.Coprime (c i) (c (finRotate k i))) :
    k % 2 = 1 ↔ (eTU c + eUU c) % 2 = 1 := by
  have := length_identity c hc
  omega

/-- A cycle of `G(A)` (as in `HasCycle`) satisfies the length identity. -/
theorem length_identity_of_cycle {A : Finset ℕ} {k : ℕ} (c : Fin k → ℕ)
    (hc : Function.Injective c ∧ (∀ i, c i ∈ A) ∧
      ∀ i : Fin k, Nat.Coprime (c i) (c (finRotate k i))) :
    k + eTU c + eUU c = 2 * tCount c + 2 * jCount c :=
  length_identity c hc.2.2

end Erdos883
