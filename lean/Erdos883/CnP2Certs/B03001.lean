import Erdos883.CnP2Certs.B03001C0

/-! Mode-P base for `[1, 3001]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 1001`, `NT = 500`, `W = 3`, `W2 = 6`. -/

namespace Erdos883.CnP2.B03001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 3001 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 3001 pU QU 1001 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 3001 pT QT 500 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 3001 1001 3 6 QU QT :=
  baseOK_of pU2 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnP2.B03001
