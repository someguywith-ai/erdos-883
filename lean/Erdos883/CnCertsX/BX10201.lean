import Erdos883.CnCertsX.BX10201C0

/-! Mode-P base for `[1, 10201]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 3401`, `NT = 1700`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.CnX.BX10201

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 10201 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 10201 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 10201 pU QU 3000 AU3 := pref_step pU2 cU2
theorem pU4 : PrefE 10201 pU QU 3401 AU4 := pref_step pU3 cU3
theorem pT1 : PrefE 10201 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 10201 pT QT 1700 AT2 := pref_step pT1 cT1

theorem ok : BaseOK 10201 3401 4 7 QU QT :=
  baseOK_of pU4 pT2 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX10201
