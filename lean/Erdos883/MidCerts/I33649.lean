import Erdos883.MidCertLib
import Erdos883.MidCerts.B33649
import Erdos883.MidCerts.B50000

/-! Mid-range certificate, interval `[33649, 50000]` (F1, agents/f1/gen_mid.py): the two-sided table
model and its validity. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid Erdos883.CnP2 Erdos883.Cn Erdos883.CnP

/-- The interval (an element of `Mid.ivs`). -/
abbrev I : Iv := ⟨33649, 50000, 256, 4⟩

theorem mem_ivs : I ∈ ivs := by decide

/-- The two-sided model from L13 base tables at `N₁ = 33649` and `N₂ = 50000`. -/
def mdl : Model :=
  twoSided I (tabOS B33649.QU 11217) (tabOS B50000.QU 16667) (tabOS B33649.QT 5608) (tabOS B50000.QT 8333)

theorem crossU : tabV B50000.QU 0 ≤ tabV B33649.QU 0 := by decide +kernel
theorem crossT : tabV B50000.QT 0 ≤ tabV B33649.QT 0 := by decide +kernel

theorem valid : ModelValid I mdl :=
  twoSided_valid I
    (clsHyp_U B33649.pU12 B50000.pU17 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossU)
    (clsHyp_T B33649.pT6 B50000.pT9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) crossT)

end Erdos883.MidCerts.I33649
