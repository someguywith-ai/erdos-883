import Erdos883.CnCertsX.BX05701C0

/-! Mode-P base for `[1, 5701]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 1901`, `NT = 950`, `W = 4`, `W2 = 6`. -/

namespace Erdos883.CnX.BX05701

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 5701 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 5701 pU QU 1901 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 5701 pT QT 950 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 5701 1901 4 6 QU QT :=
  baseOK_of pU2 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX05701
