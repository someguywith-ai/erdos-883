import Erdos883.Main
import Erdos883.MidMain

/-!
# Erdős #883 from the open asymptotic and mid-range propositions (F1)

`erdos883_of_open`: `MainConjecture` from the four open asymptotic propositions
(`RegimeSmallKappa`, `RegimeStrip`, `BoxCertificates`, `BoxSound`, for `n ≥ 81578`) and the six
open mid-range propositions (`MidBoxCerts`, `MidBoxSound`, `MidStripCerts`, `MidStripSound`,
`MidSmallKCerts`, `MidSmallKSound`, for `4801 ≤ n < 81578`); `n ≤ 4800` is
`erdos883_upTo_4800` (proved). Kept separate from `MidMain` so that `MidMain` does not depend on
the (frequently rebuilt) `CnMainX`.
-/

namespace Erdos883

open Asym Mid

theorem erdos883_of_open (hAS : RegimeSmallKappa) (hASt : RegimeStrip) (hAc : BoxCertificates)
    (hAs : BoxSound) (hBC : MidBoxCerts) (hBS : MidBoxSound) (hSC : MidStripCerts)
    (hSS : MidStripSound) (hKC : MidSmallKCerts) (hKS : MidSmallKSound) : MainConjecture :=
  mainConjecture_of_open erdos883_upTo_4800 hAS hASt hAc hAs hBC hBS hSC hSS hKC hKS

end Erdos883
