import Erdos883.MidCertLib
import Erdos883.MidCerts.B10000
import Erdos883.MidCerts.B16000

/-! Mid-range certificate, interval `[10000, 16000]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨10000, 16000, 128, 4⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = 10000` and `N₂ = 16000`. -/
def mdl : Model :=
  twoSided I (tabOS B10000.QU 3333) (tabOS B16000.QU 5333) (tabOS B10000.QT 1667) (tabOS B16000.QT 2667)

theorem crossU : tabV B16000.QU 0 ≤ tabV B10000.QU 0 := by decide +kernel
theorem crossT : tabV B16000.QT 0 ≤ tabV B10000.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U B10000.pU4 B16000.pU6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T B10000.pT2 B16000.pT3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end Erdos883.MidCerts.I10000
