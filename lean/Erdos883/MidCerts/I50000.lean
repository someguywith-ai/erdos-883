import Erdos883.MidCertLib
import Erdos883.MidCerts.B50000
import Erdos883.MidCerts.B81578

/-! Mid-range certificate, interval `[50000, 81578]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨50000, 81578, 256, 4⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = 50000` and `N₂ = 81578`. -/
def mdl : Model :=
  twoSided I (tabOS B50000.QU 16667) (tabOS B81578.QU 27193) (tabOS B50000.QT 8333) (tabOS B81578.QT 13596)

theorem crossU : tabV B81578.QU 0 ≤ tabV B50000.QU 0 := by decide +kernel
theorem crossT : tabV B81578.QT 0 ≤ tabV B50000.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U B50000.pU17 B81578.pU28 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T B50000.pT9 B81578.pT14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end Erdos883.MidCerts.I50000
