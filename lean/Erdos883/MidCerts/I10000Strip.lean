import Erdos883.MidCerts.I10000S01
import Erdos883.MidCerts.I10000S02
import Erdos883.MidCerts.I10000S03
import Erdos883.MidCerts.I10000S04
import Erdos883.MidCerts.I10000S05
import Erdos883.MidCerts.I10000S06
import Erdos883.MidCerts.I10000S07
import Erdos883.MidCerts.I10000S08
import Erdos883.MidCerts.I10000S09
import Erdos883.MidCerts.I10000S10
import Erdos883.MidCerts.I10000S11
import Erdos883.MidCerts.I10000S12
import Erdos883.MidCerts.I10000S13
import Erdos883.MidCerts.I10000S14
import Erdos883.MidCerts.I10000S15
import Erdos883.MidCerts.I10000S16
import Erdos883.MidCerts.I10000S17
import Erdos883.MidCerts.I10000S18
import Erdos883.MidCerts.I10000S19

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid

theorem strips : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia := by
  intro ia h1 h2
  interval_cases ia
  exacts [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end Erdos883.MidCerts.I10000
