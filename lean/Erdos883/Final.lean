import Erdos883.AsymBoxT10
import Erdos883.AsymBoxCertAll
import Erdos883.MidCertsAll

/-!
# Erdős #883 (Question 1): the full theorem

`MainConjecture` (see `Erdos883/Defs.lean`): for every `n`, every `A ⊆ [1,n]` with
`|A| > ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋`, and every `1 ≤ m ≤ n/6`, the coprime graph on `A`
contains an odd cycle of length `2m+1`.

Assembled from `mainConjecture_of_certs` (all soundness / regime propositions proved),
the kernel-checked box certificates (`AsymBoxCert.boxCertificates_holds`, `n ≥ 81578`) and the
kernel-checked mid-range certificates (`Mid.midBoxCerts`, `Mid.midStripCerts`,
`Mid.midSmallKCerts`, `4801 ≤ n < 81578`). No `sorry`, no `native_decide`.
-/

namespace Erdos883

/-- **Erdős #883, Question 1.** -/
theorem erdos883 : MainConjecture :=
  mainConjecture_of_certs AsymBoxCert.boxCertificates_holds Mid.midBoxCerts Mid.midStripCerts
    Mid.midSmallKCerts

end Erdos883

#print axioms Erdos883.erdos883
