import Erdos883.AsymBoxCertC4A01
import Erdos883.AsymBoxCertC4A02
import Erdos883.AsymBoxCertC4A03
import Erdos883.AsymBoxCertC4A04
import Erdos883.AsymBoxCertC4A05
import Erdos883.AsymBoxCertC4A06
import Erdos883.AsymBoxCertC4A07
import Erdos883.AsymBoxCertC4A08
import Erdos883.AsymBoxCertC4A09
import Erdos883.AsymBoxCertC4A10
import Erdos883.AsymBoxCertC4A11
import Erdos883.AsymBoxCertC4A12
import Erdos883.AsymBoxCertC4A13
import Erdos883.AsymBoxCertC4A14
import Erdos883.AsymBoxCertC4A15
import Erdos883.AsymBoxCertC4A16
import Erdos883.AsymBoxCertC4A17
import Erdos883.AsymBoxCertC4A18
import Erdos883.AsymBoxCertC4A19
import Erdos883.AsymBoxCertC4A20
import Erdos883.AsymBoxCertC4A21
import Erdos883.AsymBoxCertC4A22
import Erdos883.AsymBoxCertC4A23
import Erdos883.AsymBoxCertC4A24
import Erdos883.AsymBoxCertC4A25
import Erdos883.AsymBoxCertC4A26
import Erdos883.AsymBoxCertC4A27
import Erdos883.AsymBoxCertC4A28
import Erdos883.AsymBoxCertC4A29
import Erdos883.AsymBoxCertC4A30
import Erdos883.AsymBoxCertC4A31
import Erdos883.AsymBoxCertC4A32
import Erdos883.AsymBoxCertC4A33
import Erdos883.AsymBoxCertC4A34
import Erdos883.AsymBoxCertC4A35
import Erdos883.AsymBoxCertC4A36
import Erdos883.AsymBoxCertC4A37
import Erdos883.AsymBoxCertC4A38
import Erdos883.AsymBoxCertC4A39

/-! BoxCertificates (G5): plateau 4 (`nref = 7159295`) — every grid box. -/

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem cert : boxCertAt KP4 7159295 2048 66 MsB := by
  apply certAt_of
  intro ia ib ic hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  interval_cases ia
  exacts [col01 ib ic h3 h4 h5, col02 ib ic h3 h4 h5, col03 ib ic h3 h4 h5, col04 ib ic h3 h4 h5, col05 ib ic h3 h4 h5, col06 ib ic h3 h4 h5, col07 ib ic h3 h4 h5, col08 ib ic h3 h4 h5, col09 ib ic h3 h4 h5, col10 ib ic h3 h4 h5, col11 ib ic h3 h4 h5, col12 ib ic h3 h4 h5, col13 ib ic h3 h4 h5, col14 ib ic h3 h4 h5, col15 ib ic h3 h4 h5, col16 ib ic h3 h4 h5, col17 ib ic h3 h4 h5, col18 ib ic h3 h4 h5, col19 ib ic h3 h4 h5, col20 ib ic h3 h4 h5, col21 ib ic h3 h4 h5, col22 ib ic h3 h4 h5, col23 ib ic h3 h4 h5, col24 ib ic h3 h4 h5, col25 ib ic h3 h4 h5, col26 ib ic h3 h4 h5, col27 ib ic h3 h4 h5, col28 ib ic h3 h4 h5, col29 ib ic h3 h4 h5, col30 ib ic h3 h4 h5, col31 ib ic h3 h4 h5, col32 ib ic h3 h4 h5, col33 ib ic h3 h4 h5, col34 ib ic h3 h4 h5, col35 ib ic h3 h4 h5, col36 ib ic h3 h4 h5, col37 ib ic h3 h4 h5, col38 ib ic h3 h4 h5, col39 ib ic h3 h4 h5]

end Erdos883.AsymBoxCert.C4
