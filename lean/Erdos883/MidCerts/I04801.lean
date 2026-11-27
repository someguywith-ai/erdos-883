import Erdos883.MidCertLib
import Erdos883.MidCerts.B04801
import Erdos883.MidCerts.B06544

/-! Mid-range certificate, interval `[4801, 6544]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I04801

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨4801, 6544, 64, 4⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = 4801` and `N₂ = 6544`. -/
def mdl : Model :=
  twoSided I (tabOS B04801.QU 1601) (tabOS B06544.QU 2181) (tabOS B04801.QT 800) (tabOS B06544.QT 1091)

theorem crossU : tabV B06544.QU 0 ≤ tabV B04801.QU 0 := by decide +kernel
theorem crossT : tabV B06544.QT 0 ≤ tabV B04801.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U B04801.pU2 B06544.pU3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T B04801.pT1 B06544.pT2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end Erdos883.MidCerts.I04801
