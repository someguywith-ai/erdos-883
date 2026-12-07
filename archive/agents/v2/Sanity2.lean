import Erdos883.Main
import Erdos883.CnPMain
open Erdos883
-- non-vacuity: hypotheses satisfiable at the top of the new ranges
example : HasCycle (Finset.Icc 1 1700) (2 * 283 + 1) :=
  erdos883_upTo_1700 1700 le_rfl _ (subset_refl _) (by rw [Nat.card_Icc]; decide) 283 (by decide) (by decide)
example : HasCycle (Finset.Icc 1 800) (2 * 133 + 1) :=
  CnP.mainConjectureUpTo_P800 800 le_rfl _ (subset_refl _) (by rw [Nat.card_Icc]; decide) 133 (by decide) (by decide)
example : f 1700 = 1133 ∧ f 1698 = 1132 ∧ 1700 / 6 = 283 := by decide
-- m = 284 at n = 1700 is out of range
example : ¬ (284 ≤ 1700 / 6) := by decide
-- the top-m 6 | n case at n = 1698
example (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 1698) (hc : 1132 < A.card) : HasCycle A 567 :=
  erdos883_upTo_1700 1698 (by decide) A hA (by simpa [f] using hc) 283 (by decide) (by decide)
