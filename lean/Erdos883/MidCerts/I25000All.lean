import Erdos883.MidCerts.I25000Box
import Erdos883.MidCerts.I25000Strip
import Erdos883.MidCerts.I25000K

/-! The three certificate statements on `[25000, 33648]` (F1). -/

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym

theorem boxCert : ∃ mdl, ModelValid I mdl ∧
    ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := ⟨mdl, valid, boxes⟩
theorem stripCert : ∃ mdl, ModelValid I mdl ∧ ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia :=
  ⟨mdl, valid, strips⟩
theorem smallkCert : ∃ mdl, ModelValid I mdl ∧ SmallkPasses I mdl := ⟨mdl, valid, smallk⟩

end Erdos883.MidCerts.I25000
