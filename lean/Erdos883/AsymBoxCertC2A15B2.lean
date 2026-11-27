import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 15`, rows `ib = 10..14`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s15_10_0 : segOK KP2 1113959 1024 34 TU2 TT2 15 10 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_10_1 : segOK KP2 1113959 1024 34 TU2 TT2 15 10 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_10_2 : segOK KP2 1113959 1024 34 TU2 TT2 15 10 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 9, false), (50, Kind.UU, 8, false), (50, Kind.UU, 7, true), (50, Kind.UU, 6, true)] = true := by
  decide +kernel

theorem s15_10_3 : segOK KP2 1113959 1024 34 TU2 TT2 15 10 15
    [(50, Kind.UU, 6, true), (50, Kind.UU, 5, true), (50, Kind.UU, 4, false), (50, Kind.UU, 4, true), (50, Kind.UU, 2, false)] = true := by
  decide +kernel

theorem r15_10 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 15 10 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s15_10_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_10_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_10_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_10_3 (n := 5) rfl ic h.1 (by omega)

theorem s15_11_0 : segOK KP2 1113959 1024 34 TU2 TT2 15 11 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_11_1 : segOK KP2 1113959 1024 34 TU2 TT2 15 11 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_11_2 : segOK KP2 1113959 1024 34 TU2 TT2 15 11 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 9, false), (50, Kind.UU, 9, true), (50, Kind.UU, 7, false), (50, Kind.UU, 6, false)] = true := by
  decide +kernel

theorem s15_11_3 : segOK KP2 1113959 1024 34 TU2 TT2 15 11 15
    [(50, Kind.UU, 6, false), (50, Kind.UU, 5, false), (50, Kind.UU, 4, false), (50, Kind.UU, 9, true), (50, Kind.UU, 8, true)] = true := by
  decide +kernel

theorem r15_11 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 15 11 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s15_11_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_11_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_11_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_11_3 (n := 5) rfl ic h.1 (by omega)

theorem s15_12_0 : segOK KP2 1113959 1024 34 TU2 TT2 15 12 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_12_1 : segOK KP2 1113959 1024 34 TU2 TT2 15 12 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_12_2 : segOK KP2 1113959 1024 34 TU2 TT2 15 12 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 10, false), (50, Kind.UU, 9, false), (50, Kind.UU, 8, true), (50, Kind.UU, 6, true)] = true := by
  decide +kernel

theorem s15_12_3 : segOK KP2 1113959 1024 34 TU2 TT2 15 12 15
    [(50, Kind.UU, 5, false), (50, Kind.UU, 10, true), (50, Kind.UU, 9, true), (50, Kind.UU, 8, true), (50, Kind.UU, 7, true)] = true := by
  decide +kernel

theorem r15_12 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 15 12 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s15_12_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_12_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_12_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_12_3 (n := 5) rfl ic h.1 (by omega)

theorem s15_13_0 : segOK KP2 1113959 1024 34 TU2 TT2 15 13 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_13_1 : segOK KP2 1113959 1024 34 TU2 TT2 15 13 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_13_2 : segOK KP2 1113959 1024 34 TU2 TT2 15 13 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 10, true), (50, Kind.UU, 11, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem s15_13_3 : segOK KP2 1113959 1024 34 TU2 TT2 15 13 15
    [(50, Kind.UU, 10, true), (50, Kind.UU, 9, true), (50, Kind.UU, 8, true), (50, Kind.UU, 7, true), (50, Kind.UU, 3, true)] = true := by
  decide +kernel

theorem r15_13 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 15 13 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s15_13_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_13_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_13_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_13_3 (n := 5) rfl ic h.1 (by omega)

theorem s15_14_0 : segOK KP2 1113959 1024 34 TU2 TT2 15 14 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_14_1 : segOK KP2 1113959 1024 34 TU2 TT2 15 14 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_14_2 : segOK KP2 1113959 1024 34 TU2 TT2 15 14 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem s15_14_3 : segOK KP2 1113959 1024 34 TU2 TT2 15 14 15
    [(50, Kind.UU, 9, true), (50, Kind.UU, 8, true), (50, Kind.UU, 8, true), (50, Kind.UU, 9, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r15_14 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 15 14 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s15_14_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_14_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_14_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s15_14_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
