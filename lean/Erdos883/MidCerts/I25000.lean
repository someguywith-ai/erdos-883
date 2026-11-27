import Erdos883.MidCertLib
import Erdos883.MidCerts.B25000
import Erdos883.MidCerts.B33648

/-! Mid-range certificate, interval `[25000, 33648]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨25000, 33648, 128, 4⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = 25000` and `N₂ = 33648`. -/
def mdl : Model :=
  twoSided I (tabOS B25000.QU 8333) (tabOS B33648.QU 11216) (tabOS B25000.QT 4167) (tabOS B33648.QT 5608)

theorem crossU : tabV B33648.QU 0 ≤ tabV B25000.QU 0 := by decide +kernel
theorem crossT : tabV B33648.QT 0 ≤ tabV B25000.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U B25000.pU9 B33648.pU12 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T B25000.pT5 B33648.pT6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end Erdos883.MidCerts.I25000
