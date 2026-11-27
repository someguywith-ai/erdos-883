import Erdos883.MidCerts.I10000A01
import Erdos883.MidCerts.I10000A02
import Erdos883.MidCerts.I10000A03
import Erdos883.MidCerts.I10000A04
import Erdos883.MidCerts.I10000A05
import Erdos883.MidCerts.I10000A06
import Erdos883.MidCerts.I10000A07
import Erdos883.MidCerts.I10000A08
import Erdos883.MidCerts.I10000A09
import Erdos883.MidCerts.I10000A10
import Erdos883.MidCerts.I10000A11
import Erdos883.MidCerts.I10000A12
import Erdos883.MidCerts.I10000A13
import Erdos883.MidCerts.I10000A14
import Erdos883.MidCerts.I10000A15
import Erdos883.MidCerts.I10000A16
import Erdos883.MidCerts.I10000A17
import Erdos883.MidCerts.I10000A18
import Erdos883.MidCerts.I10000A19
import Erdos883.MidCerts.I10000A20
import Erdos883.MidCerts.I10000A21
import Erdos883.MidCerts.I10000A22
import Erdos883.MidCerts.I10000A23
import Erdos883.MidCerts.I10000A24
import Erdos883.MidCerts.I10000A25
import Erdos883.MidCerts.I10000A26
import Erdos883.MidCerts.I10000A27
import Erdos883.MidCerts.I10000A28
import Erdos883.MidCerts.I10000A29
import Erdos883.MidCerts.I10000A30
import Erdos883.MidCerts.I10000A31
import Erdos883.MidCerts.I10000A32
import Erdos883.MidCerts.I10000A33
import Erdos883.MidCerts.I10000A34
import Erdos883.MidCerts.I10000A35
import Erdos883.MidCerts.I10000A36
import Erdos883.MidCerts.I10000A37
import Erdos883.MidCerts.I10000A38
import Erdos883.MidCerts.I10000A39

/-! All non-strip boxes on `[10000, 16000]`. -/

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym

theorem boxes : ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  apply boxCerts_of_cols
  intro ia h1 h2
  interval_cases ia
  exacts [col01, col02, col03, col04, col05, col06, col07, col08, col09, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39]

end Erdos883.MidCerts.I10000
