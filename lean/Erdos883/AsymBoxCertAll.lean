import Erdos883.AsymBoxCertC0
import Erdos883.AsymBoxCertC1
import Erdos883.AsymBoxCertC2
import Erdos883.AsymBoxCertC3
import Erdos883.AsymBoxCertC4

/-! # `BoxCertificates` (G5): kernel-checked box certificates on the five plateaus. -/

namespace Erdos883.AsymBoxCert

open Erdos883.Asym

theorem boxCertificates_holds : BoxCertificates := by
  intro p hp
  simp only [plateaus, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact C0.cert
  · exact C1.cert
  · exact C2.cert
  · exact C3.cert
  · exact C4.cert

end Erdos883.AsymBoxCert
