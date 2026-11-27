import Erdos883.CnCertsX.BX08701C0

/-! Mode-P base for `[1, 8701]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 2901`, `NT = 1450`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.CnX.BX08701

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 8701 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 8701 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 8701 pU QU 2901 AU3 := pref_step pU2 cU2
theorem pT1 : PrefE 8701 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 8701 pT QT 1450 AT2 := pref_step pT1 cT1

theorem ok : BaseOK 8701 2901 4 7 QU QT :=
  baseOK_of pU3 pT2 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX08701
