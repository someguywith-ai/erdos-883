import Erdos883.AsymSoundStripTop
import Erdos883.AsymSoundCerts.AS01
import Erdos883.AsymSoundCerts.AS02
import Erdos883.AsymSoundCerts.AS03
import Erdos883.AsymSoundCerts.AS04
import Erdos883.AsymSoundCerts.AS05
import Erdos883.AsymSoundCerts.AS06
import Erdos883.AsymSoundCerts.AS07
import Erdos883.AsymSoundCerts.AS08
import Erdos883.AsymSoundCerts.AS09
import Erdos883.AsymSoundCerts.AS10
import Erdos883.AsymSoundCerts.AS11
import Erdos883.AsymSoundCerts.AS12
import Erdos883.AsymSoundCerts.AS13
import Erdos883.AsymSoundCerts.AS14
import Erdos883.AsymSoundCerts.AS15
import Erdos883.AsymSoundCerts.AS16
import Erdos883.AsymSoundCerts.AS17
import Erdos883.AsymSoundCerts.AS18
import Erdos883.AsymSoundCerts.AS19

/-!
# Asymptotic soundness (G1): `RegimeStrip` below `P7` (with the kernel-checked certificates)
-/

namespace Erdos883.AsymSound

open Erdos883.Asym Erdos883.Mid Erdos883.AsymSoundCerts.A

theorem stripCertsA : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses IS (mdlA IS) ia := by
  intro ia h1 h2
  interval_cases ia
  exacts [strip01, strip02, strip03, strip04, strip05, strip06, strip07, strip08, strip09, strip10,
    strip11, strip12, strip13, strip14, strip15, strip16, strip17, strip18, strip19]

/-- **`RegimeStrip` for `81578 ≤ n < P7`.** -/
theorem regimeStrip_lt_P7 :
    ∀ n, n0 ≤ n → n < P7 → ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic →
      StripBox ia ib ic → InBox n A m ia ib ic → HasCycle A (2 * m + 1) :=
  regimeStrip_lt_P7_of stripCertsA

end Erdos883.AsymSound
