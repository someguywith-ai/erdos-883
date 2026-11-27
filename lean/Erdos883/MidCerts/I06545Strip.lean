import Erdos883.MidCerts.I06545S01
import Erdos883.MidCerts.I06545S02
import Erdos883.MidCerts.I06545S03
import Erdos883.MidCerts.I06545S04
import Erdos883.MidCerts.I06545S05
import Erdos883.MidCerts.I06545S06
import Erdos883.MidCerts.I06545S07
import Erdos883.MidCerts.I06545S08
import Erdos883.MidCerts.I06545S09
import Erdos883.MidCerts.I06545S10
import Erdos883.MidCerts.I06545S11
import Erdos883.MidCerts.I06545S12
import Erdos883.MidCerts.I06545S13
import Erdos883.MidCerts.I06545S14
import Erdos883.MidCerts.I06545S15
import Erdos883.MidCerts.I06545S16
import Erdos883.MidCerts.I06545S17
import Erdos883.MidCerts.I06545S18
import Erdos883.MidCerts.I06545S19

namespace Erdos883.MidCerts.I06545

open Erdos883.Mid

theorem strips : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia := by
  intro ia h1 h2
  interval_cases ia
  exacts [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end Erdos883.MidCerts.I06545
