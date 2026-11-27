import Erdos883.MidCerts.I33649A01
import Erdos883.MidCerts.I33649A02
import Erdos883.MidCerts.I33649A03
import Erdos883.MidCerts.I33649A04
import Erdos883.MidCerts.I33649A05
import Erdos883.MidCerts.I33649A06
import Erdos883.MidCerts.I33649A07
import Erdos883.MidCerts.I33649A08
import Erdos883.MidCerts.I33649A09
import Erdos883.MidCerts.I33649A10
import Erdos883.MidCerts.I33649A11
import Erdos883.MidCerts.I33649A12
import Erdos883.MidCerts.I33649A13
import Erdos883.MidCerts.I33649A14
import Erdos883.MidCerts.I33649A15
import Erdos883.MidCerts.I33649A16
import Erdos883.MidCerts.I33649A17
import Erdos883.MidCerts.I33649A18
import Erdos883.MidCerts.I33649A19
import Erdos883.MidCerts.I33649A20
import Erdos883.MidCerts.I33649A21
import Erdos883.MidCerts.I33649A22
import Erdos883.MidCerts.I33649A23
import Erdos883.MidCerts.I33649A24
import Erdos883.MidCerts.I33649A25
import Erdos883.MidCerts.I33649A26
import Erdos883.MidCerts.I33649A27
import Erdos883.MidCerts.I33649A28
import Erdos883.MidCerts.I33649A29
import Erdos883.MidCerts.I33649A30
import Erdos883.MidCerts.I33649A31
import Erdos883.MidCerts.I33649A32
import Erdos883.MidCerts.I33649A33
import Erdos883.MidCerts.I33649A34
import Erdos883.MidCerts.I33649A35
import Erdos883.MidCerts.I33649A36
import Erdos883.MidCerts.I33649A37
import Erdos883.MidCerts.I33649A38
import Erdos883.MidCerts.I33649A39

/-! All non-strip boxes on `[33649, 50000]`. -/

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid Erdos883.Asym

theorem boxes : ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  apply boxCerts_of_cols
  intro ia h1 h2
  interval_cases ia
  exacts [col01, col02, col03, col04, col05, col06, col07, col08, col09, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39]

end Erdos883.MidCerts.I33649
