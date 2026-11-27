import Erdos883.MidCerts.I06545A01
import Erdos883.MidCerts.I06545A02
import Erdos883.MidCerts.I06545A03
import Erdos883.MidCerts.I06545A04
import Erdos883.MidCerts.I06545A05
import Erdos883.MidCerts.I06545A06
import Erdos883.MidCerts.I06545A07
import Erdos883.MidCerts.I06545A08
import Erdos883.MidCerts.I06545A09
import Erdos883.MidCerts.I06545A10
import Erdos883.MidCerts.I06545A11
import Erdos883.MidCerts.I06545A12
import Erdos883.MidCerts.I06545A13
import Erdos883.MidCerts.I06545A14
import Erdos883.MidCerts.I06545A15
import Erdos883.MidCerts.I06545A16
import Erdos883.MidCerts.I06545A17
import Erdos883.MidCerts.I06545A18
import Erdos883.MidCerts.I06545A19
import Erdos883.MidCerts.I06545A20
import Erdos883.MidCerts.I06545A21
import Erdos883.MidCerts.I06545A22
import Erdos883.MidCerts.I06545A23
import Erdos883.MidCerts.I06545A24
import Erdos883.MidCerts.I06545A25
import Erdos883.MidCerts.I06545A26
import Erdos883.MidCerts.I06545A27
import Erdos883.MidCerts.I06545A28
import Erdos883.MidCerts.I06545A29
import Erdos883.MidCerts.I06545A30
import Erdos883.MidCerts.I06545A31
import Erdos883.MidCerts.I06545A32
import Erdos883.MidCerts.I06545A33
import Erdos883.MidCerts.I06545A34
import Erdos883.MidCerts.I06545A35
import Erdos883.MidCerts.I06545A36
import Erdos883.MidCerts.I06545A37
import Erdos883.MidCerts.I06545A38
import Erdos883.MidCerts.I06545A39

/-! All non-strip boxes on `[6545, 10000]`. -/

namespace Erdos883.MidCerts.I06545

open Erdos883.Mid Erdos883.Asym

theorem boxes : ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  apply boxCerts_of_cols
  intro ia h1 h2
  interval_cases ia
  exacts [col01, col02, col03, col04, col05, col06, col07, col08, col09, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39]

end Erdos883.MidCerts.I06545
