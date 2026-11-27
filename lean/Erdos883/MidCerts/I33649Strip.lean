import Erdos883.MidCerts.I33649S01
import Erdos883.MidCerts.I33649S02
import Erdos883.MidCerts.I33649S03
import Erdos883.MidCerts.I33649S04
import Erdos883.MidCerts.I33649S05
import Erdos883.MidCerts.I33649S06
import Erdos883.MidCerts.I33649S07
import Erdos883.MidCerts.I33649S08
import Erdos883.MidCerts.I33649S09
import Erdos883.MidCerts.I33649S10
import Erdos883.MidCerts.I33649S11
import Erdos883.MidCerts.I33649S12
import Erdos883.MidCerts.I33649S13
import Erdos883.MidCerts.I33649S14
import Erdos883.MidCerts.I33649S15
import Erdos883.MidCerts.I33649S16
import Erdos883.MidCerts.I33649S17
import Erdos883.MidCerts.I33649S18
import Erdos883.MidCerts.I33649S19

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid

theorem strips : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses I mdl ia := by
  intro ia h1 h2
  interval_cases ia
  exacts [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]

end Erdos883.MidCerts.I33649
