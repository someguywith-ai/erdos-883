import Erdos883.MidCerts.I50000A01
import Erdos883.MidCerts.I50000A02
import Erdos883.MidCerts.I50000A03
import Erdos883.MidCerts.I50000A04
import Erdos883.MidCerts.I50000A05
import Erdos883.MidCerts.I50000A06
import Erdos883.MidCerts.I50000A07
import Erdos883.MidCerts.I50000A08
import Erdos883.MidCerts.I50000A09
import Erdos883.MidCerts.I50000A10
import Erdos883.MidCerts.I50000A11
import Erdos883.MidCerts.I50000A12
import Erdos883.MidCerts.I50000A13
import Erdos883.MidCerts.I50000A14
import Erdos883.MidCerts.I50000A15
import Erdos883.MidCerts.I50000A16
import Erdos883.MidCerts.I50000A17
import Erdos883.MidCerts.I50000A18
import Erdos883.MidCerts.I50000A19
import Erdos883.MidCerts.I50000A20
import Erdos883.MidCerts.I50000A21
import Erdos883.MidCerts.I50000A22
import Erdos883.MidCerts.I50000A23
import Erdos883.MidCerts.I50000A24
import Erdos883.MidCerts.I50000A25
import Erdos883.MidCerts.I50000A26
import Erdos883.MidCerts.I50000A27
import Erdos883.MidCerts.I50000A28
import Erdos883.MidCerts.I50000A29
import Erdos883.MidCerts.I50000A30
import Erdos883.MidCerts.I50000A31
import Erdos883.MidCerts.I50000A32
import Erdos883.MidCerts.I50000A33
import Erdos883.MidCerts.I50000A34
import Erdos883.MidCerts.I50000A35
import Erdos883.MidCerts.I50000A36
import Erdos883.MidCerts.I50000A37
import Erdos883.MidCerts.I50000A38
import Erdos883.MidCerts.I50000A39

/-! All non-strip boxes on `[50000, 81578]`. -/

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym

theorem boxes : ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  apply boxCerts_of_cols
  intro ia h1 h2
  interval_cases ia
  exacts [col01, col02, col03, col04, col05, col06, col07, col08, col09, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39]

end Erdos883.MidCerts.I50000
