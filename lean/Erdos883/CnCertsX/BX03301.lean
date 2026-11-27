import Erdos883.CnCertsX.BX03301C0

/-! Mode-P base for `[1, 3301]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 1101`, `NT = 550`, `W = 3`, `W2 = 6`. -/

namespace Erdos883.CnX.BX03301

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 3301 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 3301 pU QU 1101 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 3301 pT QT 550 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 3301 1101 3 6 QU QT :=
  baseOK_of pU2 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX03301
