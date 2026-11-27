import Erdos883.CnCertsX.BX04501C0

/-! Mode-P base for `[1, 4501]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 1501`, `NT = 750`, `W = 3`, `W2 = 6`. -/

namespace Erdos883.CnX.BX04501

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 4501 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 4501 pU QU 1501 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 4501 pT QT 750 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 4501 1501 3 6 QU QT :=
  baseOK_of pU2 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX04501
