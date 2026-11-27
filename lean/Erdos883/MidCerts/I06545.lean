import Erdos883.MidCertLib
import Erdos883.MidCerts.B06545
import Erdos883.MidCerts.B10000

/-! Mid-range certificate, interval `[6545, 10000]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I06545

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨6545, 10000, 128, 4⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = 6545` and `N₂ = 10000`. -/
def mdl : Model :=
  twoSided I (tabOS B06545.QU 2182) (tabOS B10000.QU 3333) (tabOS B06545.QT 1091) (tabOS B10000.QT 1667)

theorem crossU : tabV B10000.QU 0 ≤ tabV B06545.QU 0 := by decide +kernel
theorem crossT : tabV B10000.QT 0 ≤ tabV B06545.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U B06545.pU3 B10000.pU4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T B06545.pT2 B10000.pT2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end Erdos883.MidCerts.I06545
