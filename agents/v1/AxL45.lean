import Erdos883.Domination
import Erdos883.SieveW
import Erdos883.TheoremP
#print axioms Erdos883.mainConjectureAt_one
#print axioms Erdos883.Sieve.ie_count
#print axioms Erdos883.Sieve.poolEv_err
#print axioms Erdos883.Sieve.poolT_err
#print axioms Erdos883.Sieve.poolE_err
#print axioms Erdos883.Sieve.poolU_err
#print axioms Erdos883.Sieve.LEv_lower
#print axioms Erdos883.Sieve.LT_lower
#print axioms Erdos883.Sieve.LE_lower
#print axioms Erdos883.Sieve.LT1_lower
#print axioms Erdos883.Sieve.LU1_lower
#print axioms Erdos883.Sieve.rho5_mul_ge
#print axioms Erdos883.Sieve.omega5_le_W_140316
#print axioms Erdos883.Sieve.omega5_mul_le_W2_140316
#print axioms Erdos883.Dom.rank_domination
#print axioms Erdos883.Dom.lemmaX_tau
#print axioms Erdos883.Dom.lemmaX_u'
#print axioms Erdos883.Dom.lemmaD_IL
#print axioms Erdos883.Dom.lemmaD_IL_sorted
#print axioms Erdos883.Dom.IL_last_free_profile
#print axioms Erdos883.Dom.SubDom.good
#print axioms Erdos883.Dom.goodList_iff_good
#print axioms Erdos883.Dom.bridge_chain_dom
-- sieve non-vacuity: u = 1 instance
example (n : ℕ) : (n / 6 : ℚ) * 1 - 2 ^ 0 / 2 ≤ (Finset.card ((Finset.Icc 1 n).filter (fun x => Erdos883.Sieve.Tc x ∧ Nat.Coprime x 1)) : ℚ) :=
  Erdos883.Sieve.LT1_lower n 1 0 1 one_ne_zero (by decide) (by simp [Erdos883.Sieve.rho5, Erdos883.Sieve.rhoS, Erdos883.Sieve.P5]) (by simp [Erdos883.Sieve.omega5, Erdos883.Sieve.P5])
