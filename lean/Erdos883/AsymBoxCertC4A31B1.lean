import Erdos883.AsymBoxCertP4
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 4 (`nref = 7159295`), column
`ia = 31`, rows `ib = 5..9`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s31_05_0 : segOK KP4 7159295 2048 66 TU4 TT4 31 5 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_05_1 : segOK KP4 7159295 2048 66 TU4 TT4 31 5 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_05_2 : segOK KP4 7159295 2048 66 TU4 TT4 31 5 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_05_3 : segOK KP4 7159295 2048 66 TU4 TT4 31 5 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r31_05 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 31 5 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s31_05_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_05_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_05_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_05_3 (n := 5) rfl ic h.1 (by omega)

theorem s31_06_0 : segOK KP4 7159295 2048 66 TU4 TT4 31 6 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_06_1 : segOK KP4 7159295 2048 66 TU4 TT4 31 6 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_06_2 : segOK KP4 7159295 2048 66 TU4 TT4 31 6 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_06_3 : segOK KP4 7159295 2048 66 TU4 TT4 31 6 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r31_06 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 31 6 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s31_06_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_06_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_06_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_06_3 (n := 5) rfl ic h.1 (by omega)

theorem s31_07_0 : segOK KP4 7159295 2048 66 TU4 TT4 31 7 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_07_1 : segOK KP4 7159295 2048 66 TU4 TT4 31 7 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_07_2 : segOK KP4 7159295 2048 66 TU4 TT4 31 7 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_07_3 : segOK KP4 7159295 2048 66 TU4 TT4 31 7 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r31_07 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 31 7 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s31_07_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_07_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_07_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_07_3 (n := 5) rfl ic h.1 (by omega)

theorem s31_08_0 : segOK KP4 7159295 2048 66 TU4 TT4 31 8 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_08_1 : segOK KP4 7159295 2048 66 TU4 TT4 31 8 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_08_2 : segOK KP4 7159295 2048 66 TU4 TT4 31 8 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_08_3 : segOK KP4 7159295 2048 66 TU4 TT4 31 8 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r31_08 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 31 8 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s31_08_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_08_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_08_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_08_3 (n := 5) rfl ic h.1 (by omega)

theorem s31_09_0 : segOK KP4 7159295 2048 66 TU4 TT4 31 9 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_09_1 : segOK KP4 7159295 2048 66 TU4 TT4 31 9 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_09_2 : segOK KP4 7159295 2048 66 TU4 TT4 31 9 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s31_09_3 : segOK KP4 7159295 2048 66 TU4 TT4 31 9 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r31_09 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 31 9 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s31_09_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_09_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_09_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s31_09_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C4
