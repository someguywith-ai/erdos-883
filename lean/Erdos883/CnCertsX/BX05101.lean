import Erdos883.CnCertsX.BX05101C0

/-! Mode-P base for `[1, 5101]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 1701`, `NT = 850`, `W = 4`, `W2 = 6`. -/

namespace Erdos883.CnX.BX05101

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 5101 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 5101 pU QU 1701 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 5101 pT QT 850 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 5101 1701 4 6 QU QT :=
  baseOK_of pU2 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX05101
