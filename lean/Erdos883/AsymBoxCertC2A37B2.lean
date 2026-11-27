import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 37`, rows `ib = 10..14`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s37_10_0 : segOK KP2 1113959 1024 34 TU2 TT2 37 10 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_10_1 : segOK KP2 1113959 1024 34 TU2 TT2 37 10 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_10_2 : segOK KP2 1113959 1024 34 TU2 TT2 37 10 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_10_3 : segOK KP2 1113959 1024 34 TU2 TT2 37 10 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_10 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 37 10 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s37_10_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_10_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_10_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_10_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_11_0 : segOK KP2 1113959 1024 34 TU2 TT2 37 11 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_11_1 : segOK KP2 1113959 1024 34 TU2 TT2 37 11 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_11_2 : segOK KP2 1113959 1024 34 TU2 TT2 37 11 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_11_3 : segOK KP2 1113959 1024 34 TU2 TT2 37 11 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_11 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 37 11 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s37_11_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_11_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_11_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_11_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_12_0 : segOK KP2 1113959 1024 34 TU2 TT2 37 12 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_12_1 : segOK KP2 1113959 1024 34 TU2 TT2 37 12 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_12_2 : segOK KP2 1113959 1024 34 TU2 TT2 37 12 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_12_3 : segOK KP2 1113959 1024 34 TU2 TT2 37 12 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_12 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 37 12 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s37_12_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_12_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_12_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_12_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_13_0 : segOK KP2 1113959 1024 34 TU2 TT2 37 13 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_13_1 : segOK KP2 1113959 1024 34 TU2 TT2 37 13 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_13_2 : segOK KP2 1113959 1024 34 TU2 TT2 37 13 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_13_3 : segOK KP2 1113959 1024 34 TU2 TT2 37 13 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_13 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 37 13 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s37_13_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_13_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_13_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_13_3 (n := 5) rfl ic h.1 (by omega)

theorem s37_14_0 : segOK KP2 1113959 1024 34 TU2 TT2 37 14 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_14_1 : segOK KP2 1113959 1024 34 TU2 TT2 37 14 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_14_2 : segOK KP2 1113959 1024 34 TU2 TT2 37 14 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s37_14_3 : segOK KP2 1113959 1024 34 TU2 TT2 37 14 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r37_14 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 37 14 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s37_14_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_14_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_14_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s37_14_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
