import Erdos883.AsymBoxT8

/-!
# BoxSound tail (G4), part T9: **`Asym.BoxSound` proved**

`boxSound_holds` : G3's `boxSound_of_cores` applied to the three proved core statements.
-/

namespace Erdos883.AsymBoxG

/-- **BoxSound** (all `n ≥ n_ref`; `n < P7` by G3, `n ≥ P7` by the cores `T7`, `T8`). -/
theorem boxSound_holds : Erdos883.Asym.BoxSound :=
  boxSound_of_cores boxTailTU_holds boxTailUU_holds boxTailUU0_holds

end Erdos883.AsymBoxG

#print axioms Erdos883.AsymBoxG.boxTailTU_holds
#print axioms Erdos883.AsymBoxG.boxTailUU_holds
#print axioms Erdos883.AsymBoxG.boxTailUU0_holds
#print axioms Erdos883.AsymBoxG.boxSound_holds
