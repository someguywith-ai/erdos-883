import Erdos883.CnCertsX.BX06001C0

/-! Mode-P base for `[1, 6001]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 2001`, `NT = 1000`, `W = 4`, `W2 = 6`. -/

namespace Erdos883.CnX.BX06001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 6001 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 6001 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 6001 pU QU 2001 AU3 := pref_step pU2 cU2
theorem pT1 : PrefE 6001 pT QT 1000 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 6001 2001 4 6 QU QT :=
  baseOK_of pU3 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX06001
