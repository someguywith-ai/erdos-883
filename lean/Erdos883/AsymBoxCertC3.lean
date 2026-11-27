import Erdos883.AsymBoxCertC3A01
import Erdos883.AsymBoxCertC3A02
import Erdos883.AsymBoxCertC3A03
import Erdos883.AsymBoxCertC3A04
import Erdos883.AsymBoxCertC3A05
import Erdos883.AsymBoxCertC3A06
import Erdos883.AsymBoxCertC3A07
import Erdos883.AsymBoxCertC3A08
import Erdos883.AsymBoxCertC3A09
import Erdos883.AsymBoxCertC3A10
import Erdos883.AsymBoxCertC3A11
import Erdos883.AsymBoxCertC3A12
import Erdos883.AsymBoxCertC3A13
import Erdos883.AsymBoxCertC3A14
import Erdos883.AsymBoxCertC3A15
import Erdos883.AsymBoxCertC3A16
import Erdos883.AsymBoxCertC3A17
import Erdos883.AsymBoxCertC3A18
import Erdos883.AsymBoxCertC3A19
import Erdos883.AsymBoxCertC3A20
import Erdos883.AsymBoxCertC3A21
import Erdos883.AsymBoxCertC3A22
import Erdos883.AsymBoxCertC3A23
import Erdos883.AsymBoxCertC3A24
import Erdos883.AsymBoxCertC3A25
import Erdos883.AsymBoxCertC3A26
import Erdos883.AsymBoxCertC3A27
import Erdos883.AsymBoxCertC3A28
import Erdos883.AsymBoxCertC3A29
import Erdos883.AsymBoxCertC3A30
import Erdos883.AsymBoxCertC3A31
import Erdos883.AsymBoxCertC3A32
import Erdos883.AsymBoxCertC3A33
import Erdos883.AsymBoxCertC3A34
import Erdos883.AsymBoxCertC3A35
import Erdos883.AsymBoxCertC3A36
import Erdos883.AsymBoxCertC3A37
import Erdos883.AsymBoxCertC3A38
import Erdos883.AsymBoxCertC3A39

/-! BoxCertificates (G5): plateau 3 (`nref = 1616615`) — every grid box. -/

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem cert : boxCertAt KP3 1616615 1024 66 MsB := by
  apply certAt_of
  intro ia ib ic hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  interval_cases ia
  exacts [col01 ib ic h3 h4 h5, col02 ib ic h3 h4 h5, col03 ib ic h3 h4 h5, col04 ib ic h3 h4 h5, col05 ib ic h3 h4 h5, col06 ib ic h3 h4 h5, col07 ib ic h3 h4 h5, col08 ib ic h3 h4 h5, col09 ib ic h3 h4 h5, col10 ib ic h3 h4 h5, col11 ib ic h3 h4 h5, col12 ib ic h3 h4 h5, col13 ib ic h3 h4 h5, col14 ib ic h3 h4 h5, col15 ib ic h3 h4 h5, col16 ib ic h3 h4 h5, col17 ib ic h3 h4 h5, col18 ib ic h3 h4 h5, col19 ib ic h3 h4 h5, col20 ib ic h3 h4 h5, col21 ib ic h3 h4 h5, col22 ib ic h3 h4 h5, col23 ib ic h3 h4 h5, col24 ib ic h3 h4 h5, col25 ib ic h3 h4 h5, col26 ib ic h3 h4 h5, col27 ib ic h3 h4 h5, col28 ib ic h3 h4 h5, col29 ib ic h3 h4 h5, col30 ib ic h3 h4 h5, col31 ib ic h3 h4 h5, col32 ib ic h3 h4 h5, col33 ib ic h3 h4 h5, col34 ib ic h3 h4 h5, col35 ib ic h3 h4 h5, col36 ib ic h3 h4 h5, col37 ib ic h3 h4 h5, col38 ib ic h3 h4 h5, col39 ib ic h3 h4 h5]

end Erdos883.AsymBoxCert.C3
