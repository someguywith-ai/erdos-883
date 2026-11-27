import Erdos883.AsymZ2StripCerts.ZS01
import Erdos883.AsymZ2StripCerts.ZS02
import Erdos883.AsymZ2StripCerts.ZS03
import Erdos883.AsymZ2StripCerts.ZS04
import Erdos883.AsymZ2StripCerts.ZS05
import Erdos883.AsymZ2StripCerts.ZS06
import Erdos883.AsymZ2StripCerts.ZS07
import Erdos883.AsymZ2StripCerts.ZS08
import Erdos883.AsymZ2StripCerts.ZS09
import Erdos883.AsymZ2StripCerts.ZS10
import Erdos883.AsymZ2StripCerts.ZS11
import Erdos883.AsymZ2StripCerts.ZS12
import Erdos883.AsymZ2StripCerts.ZS13
import Erdos883.AsymZ2StripCerts.ZS14
import Erdos883.AsymZ2StripCerts.ZS15
import Erdos883.AsymZ2StripCerts.ZS16
import Erdos883.AsymZ2StripCerts.ZS17
import Erdos883.AsymZ2StripCerts.ZS18
import Erdos883.AsymZ2StripCerts.ZS19
import Erdos883.AsymZ2SmallKTop

/-!
# Theorem Z2 (G2): `RegimeStripTail` and `RegimeSmallKappaTail` are proved

* `regimeStripTail_holds` : the strip for `n ≥ P7` (1,045 kernel certificates `ZS01`–`ZS19`).
* `regimeStrip_holds` : the strip for all `n ≥ n0` (with G1's `n < P7` part).
* `asymTop_of_box` : `AsymTop` now follows from `BoxCertificates` and `BoxSound` alone.
-/

namespace Erdos883.AsymZ2

open Erdos883.Asym

theorem stripPassesZ_all : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPassesZ ia := by
  intro ia h1 h2
  interval_cases ia
  · exact Erdos883.AsymZ2StripCerts.passes01
  · exact Erdos883.AsymZ2StripCerts.passes02
  · exact Erdos883.AsymZ2StripCerts.passes03
  · exact Erdos883.AsymZ2StripCerts.passes04
  · exact Erdos883.AsymZ2StripCerts.passes05
  · exact Erdos883.AsymZ2StripCerts.passes06
  · exact Erdos883.AsymZ2StripCerts.passes07
  · exact Erdos883.AsymZ2StripCerts.passes08
  · exact Erdos883.AsymZ2StripCerts.passes09
  · exact Erdos883.AsymZ2StripCerts.passes10
  · exact Erdos883.AsymZ2StripCerts.passes11
  · exact Erdos883.AsymZ2StripCerts.passes12
  · exact Erdos883.AsymZ2StripCerts.passes13
  · exact Erdos883.AsymZ2StripCerts.passes14
  · exact Erdos883.AsymZ2StripCerts.passes15
  · exact Erdos883.AsymZ2StripCerts.passes16
  · exact Erdos883.AsymZ2StripCerts.passes17
  · exact Erdos883.AsymZ2StripCerts.passes18
  · exact Erdos883.AsymZ2StripCerts.passes19

/-- **`RegimeStripTail` holds.** -/
theorem regimeStripTail_holds : Erdos883.AsymSound.RegimeStripTail :=
  regimeStripTail_of_certs stripPassesZ_all

/-- **`RegimeStrip` for all `n ≥ n0`.** -/
theorem regimeStrip_holds : RegimeStrip :=
  Erdos883.AsymSound.regimeStrip_of_tail regimeStripTail_holds

/-- **`AsymTop` from the box Props alone.** -/
theorem asymTop_of_box (hcert : BoxCertificates) (hsound : BoxSound) : AsymTop :=
  Erdos883.AsymSound.asymTop_of_tails regimeSmallKappaTail_holds regimeStripTail_holds hcert hsound

end Erdos883.AsymZ2

#print axioms Erdos883.AsymZ2.regimeStripTail_holds
#print axioms Erdos883.AsymZ2.regimeSmallKappaTail_holds
#print axioms Erdos883.AsymZ2.asymTop_of_box
