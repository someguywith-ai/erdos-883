import Erdos883.MidCerts.I04801A01
import Erdos883.MidCerts.I04801A02
import Erdos883.MidCerts.I04801A03
import Erdos883.MidCerts.I04801A04
import Erdos883.MidCerts.I04801A05
import Erdos883.MidCerts.I04801A06
import Erdos883.MidCerts.I04801A07
import Erdos883.MidCerts.I04801A08
import Erdos883.MidCerts.I04801A09
import Erdos883.MidCerts.I04801A10
import Erdos883.MidCerts.I04801A11
import Erdos883.MidCerts.I04801A12
import Erdos883.MidCerts.I04801A13
import Erdos883.MidCerts.I04801A14
import Erdos883.MidCerts.I04801A15
import Erdos883.MidCerts.I04801A16
import Erdos883.MidCerts.I04801A17
import Erdos883.MidCerts.I04801A18
import Erdos883.MidCerts.I04801A19
import Erdos883.MidCerts.I04801A20
import Erdos883.MidCerts.I04801A21
import Erdos883.MidCerts.I04801A22
import Erdos883.MidCerts.I04801A23
import Erdos883.MidCerts.I04801A24
import Erdos883.MidCerts.I04801A25
import Erdos883.MidCerts.I04801A26
import Erdos883.MidCerts.I04801A27
import Erdos883.MidCerts.I04801A28
import Erdos883.MidCerts.I04801A29
import Erdos883.MidCerts.I04801A30
import Erdos883.MidCerts.I04801A31
import Erdos883.MidCerts.I04801A32
import Erdos883.MidCerts.I04801A33
import Erdos883.MidCerts.I04801A34
import Erdos883.MidCerts.I04801A35
import Erdos883.MidCerts.I04801A36
import Erdos883.MidCerts.I04801A37
import Erdos883.MidCerts.I04801A38
import Erdos883.MidCerts.I04801A39

/-! All non-strip boxes on `[4801, 6544]`. -/

namespace Erdos883.MidCerts.I04801

open Erdos883.Mid Erdos883.Asym

theorem boxes : ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  apply boxCerts_of_cols
  intro ia h1 h2
  interval_cases ia
  exacts [col01, col02, col03, col04, col05, col06, col07, col08, col09, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39]

end Erdos883.MidCerts.I04801
