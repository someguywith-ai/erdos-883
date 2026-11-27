import Erdos883.AsymZ2SmallK
import Erdos883.AsymSoundFinal
import Erdos883.MidFast
import Erdos883.Bridge

/-!
# Theorem Z2 (G2), part 5: `RegimeSmallKappaTail` is proved

One kernel check (`certZ`: the `T`-only certificate for `mdlZ`, `M = 4`, slack `≥ needZ + EZ·uwZ`)
covers every `n ≥ P7`.
-/

namespace Erdos883.AsymZ2

open Finset Erdos883.Asym Erdos883.Mid Erdos883.MidSound Erdos883.Assembly

/-- The single small-`κ` certificate for all `n ≥ P7`. -/
theorem certZ : needZ + EZ * uwZ ≤
    fastSlack (buildTOnly ⟨mdlZ, uwZ, 4, 0⟩ (loZ, hiZ) (1 / 20)) uwZ 0 := by
  have h : decide (needZ + EZ * uwZ ≤
      fastSlack (buildTOnly ⟨mdlZ, uwZ, 4, 0⟩ (loZ, hiZ) (1 / 20)) uwZ 0) = true := by
    decide +kernel
  exact of_decide_eq_true h

/-- **`RegimeSmallKappaTail` holds.** -/
theorem regimeSmallKappaTail_holds : Erdos883.AsymSound.RegimeSmallKappaTail := by
  intro n hn A m hI hk
  have hn' : 37182145 ≤ n := hn
  exact hasCycle_of_supplies lemmaGStatement_holds
    (smallk_tail_core hn' hI hk (M := 4) (by norm_num) (by norm_num)
      (certZ.trans (fastSlack_le _ _ _)))

/-- **`RegimeSmallKappa` for all `n ≥ n0`** (G1's `n < P7` part plus the tail). -/
theorem regimeSmallKappa_holds : RegimeSmallKappa :=
  Erdos883.AsymSound.regimeSmallKappa_of_tail regimeSmallKappaTail_holds

end Erdos883.AsymZ2

#print axioms Erdos883.AsymZ2.regimeSmallKappaTail_holds
#print axioms Erdos883.AsymZ2.regimeSmallKappa_holds
