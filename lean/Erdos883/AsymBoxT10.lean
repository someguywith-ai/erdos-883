import Erdos883.AsymBoxT9
import Erdos883.AsymZ2Final
import Erdos883.MidFinal
import Erdos883.MidSoundB7
import Erdos883.MidSoundS8
import Erdos883.MidSoundK

/-!
# Erdős #883 conditional only on certificates (G4)

NOT BUILT by G4: `MidFinal` imports `Main`/`CnMainX`, which the background builders are rebuilding.
`MainConjecture` from the box certificates (`BoxCertificates`) and the three mid-range certificate
propositions; every soundness / regime proposition is a theorem.
-/

namespace Erdos883

theorem mainConjecture_of_certs (hAc : Asym.BoxCertificates) (hBC : Mid.MidBoxCerts)
    (hSC : Mid.MidStripCerts) (hKC : Mid.MidSmallKCerts) : MainConjecture :=
  erdos883_of_open AsymZ2.regimeSmallKappa_holds AsymZ2.regimeStrip_holds hAc
    AsymBoxG.boxSound_holds hBC MidSound.midBoxSound hSC MidSound.midStripSound hKC
    MidSound.midSmallKSound

end Erdos883

#print axioms Erdos883.mainConjecture_of_certs
