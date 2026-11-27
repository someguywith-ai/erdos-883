import Erdos883.MidCertLib
import Erdos883.MidCerts.B16000
import Erdos883.MidCerts.B25000

/-! Mid-range certificate, interval `[16000, 25000]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I16000

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨16000, 25000, 128, 4⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = 16000` and `N₂ = 25000`. -/
def mdl : Model :=
  twoSided I (tabOS B16000.QU 5333) (tabOS B25000.QU 8333) (tabOS B16000.QT 2667) (tabOS B25000.QT 4167)

theorem crossU : tabV B25000.QU 0 ≤ tabV B16000.QU 0 := by decide +kernel
theorem crossT : tabV B25000.QT 0 ≤ tabV B16000.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U B16000.pU6 B25000.pU9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T B16000.pT3 B25000.pT5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end Erdos883.MidCerts.I16000
