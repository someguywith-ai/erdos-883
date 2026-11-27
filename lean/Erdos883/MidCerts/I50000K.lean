import Erdos883.MidCerts.I50000

/-! Small-`κ` certificate on `[50000, 81578]` (F1). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid

theorem k0 : smallkSubG (fastSlackI I) I mdl 12 (((0 : ℕ) : ℚ) / 200) (min (((0 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k1 : smallkSubG (fastSlackI I) I mdl 12 (((1 : ℕ) : ℚ) / 200) (min (((1 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k2 : smallkSubG (fastSlackI I) I mdl 12 (((2 : ℕ) : ℚ) / 200) (min (((2 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k3 : smallkSubG (fastSlackI I) I mdl 12 (((3 : ℕ) : ℚ) / 200) (min (((3 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k4 : smallkSubG (fastSlackI I) I mdl 12 (((4 : ℕ) : ℚ) / 200) (min (((4 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k5 : smallkSubG (fastSlackI I) I mdl 12 (((5 : ℕ) : ℚ) / 200) (min (((5 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k6 : smallkSubG (fastSlackI I) I mdl 12 (((6 : ℕ) : ℚ) / 200) (min (((6 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k7 : smallkSubG (fastSlackI I) I mdl 12 (((7 : ℕ) : ℚ) / 200) (min (((7 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k8 : smallkSubG (fastSlackI I) I mdl 12 (((8 : ℕ) : ℚ) / 200) (min (((8 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem k9 : smallkSubG (fastSlackI I) I mdl 12 (((9 : ℕ) : ℚ) / 200) (min (((9 : ℕ) : ℚ) / 200 + 1 / 200) H) = true := by
  decide +kernel

theorem smallk : SmallkPasses I mdl := smallkPasses_of_fast (fun i hi => by
  interval_cases i
  exacts [⟨_, k0⟩, ⟨_, k1⟩, ⟨_, k2⟩, ⟨_, k3⟩, ⟨_, k4⟩, ⟨_, k5⟩, ⟨_, k6⟩, ⟨_, k7⟩, ⟨_, k8⟩, ⟨_, k9⟩])

end Erdos883.MidCerts.I50000
