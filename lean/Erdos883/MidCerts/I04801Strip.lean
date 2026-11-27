import Erdos883.MidCerts.I04801S01
import Erdos883.MidCerts.I04801S02
import Erdos883.MidCerts.I04801S03
import Erdos883.MidCerts.I04801S04
import Erdos883.MidCerts.I04801S05
import Erdos883.MidCerts.I04801S06
import Erdos883.MidCerts.I04801S07
import Erdos883.MidCerts.I04801S08
import Erdos883.MidCerts.I04801S09
import Erdos883.MidCerts.I04801S10
import Erdos883.MidCerts.I04801S11
import Erdos883.MidCerts.I04801S12
import Erdos883.MidCerts.I04801S13
import Erdos883.MidCerts.I04801S14
import Erdos883.MidCerts.I04801S15
import Erdos883.MidCerts.I04801S16
import Erdos883.MidCerts.I04801S17
import Erdos883.MidCerts.I04801S18
import Erdos883.MidCerts.I04801S19

namespace Erdos883.MidCerts.I04801

open Erdos883.Mid

theorem strips : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia := by
  intro ia h1 h2
  interval_cases ia
  exacts [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end Erdos883.MidCerts.I04801
