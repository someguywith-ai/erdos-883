import Erdos883.AsymBoxCertP4
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 4 (`nref = 7159295`), column
`ia = 10`, rows `ib = 5..9`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s10_05_0 : segOK KP4 7159295 2048 66 TU4 TT4 10 5 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 1, true), (50, Kind.TU, 8, true), (50, Kind.TU, 5, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem s10_05_1 : segOK KP4 7159295 2048 66 TU4 TT4 10 5 5
    [(50, Kind.TU, 7, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_05_2 : segOK KP4 7159295 2048 66 TU4 TT4 10 5 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 12, true), (50, Kind.TU, 12, true), (50, Kind.TU, 6, true), (50, Kind.TU, 5, true)] = true := by
  decide +kernel

theorem s10_05_3 : segOK KP4 7159295 2048 66 TU4 TT4 10 5 15
    [(50, Kind.TU, 5, true), (50, Kind.TU, 4, false), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem r10_05 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 10 5 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s10_05_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_05_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_05_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_05_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_06_0 : segOK KP4 7159295 2048 66 TU4 TT4 10 6 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 1, true), (50, Kind.TU, 8, true), (50, Kind.TU, 4, true), (50, Kind.TU, 3, true)] = true := by
  decide +kernel

theorem s10_06_1 : segOK KP4 7159295 2048 66 TU4 TT4 10 6 5
    [(50, Kind.TU, 7, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_06_2 : segOK KP4 7159295 2048 66 TU4 TT4 10 6 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 12, true), (50, Kind.TU, 6, true), (50, Kind.TU, 5, false), (50, Kind.TU, 5, true)] = true := by
  decide +kernel

theorem s10_06_3 : segOK KP4 7159295 2048 66 TU4 TT4 10 6 15
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem r10_06 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 10 6 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s10_06_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_06_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_06_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_06_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_07_0 : segOK KP4 7159295 2048 66 TU4 TT4 10 7 0
    [(50, Kind.TU, 1, true), (50, Kind.TU, 9, true), (50, Kind.TU, 7, true), (50, Kind.TU, 9, true), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem s10_07_1 : segOK KP4 7159295 2048 66 TU4 TT4 10 7 5
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_07_2 : segOK KP4 7159295 2048 66 TU4 TT4 10 7 10
    [(50, Kind.TU, 6, true), (50, Kind.TU, 6, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_07_3 : segOK KP4 7159295 2048 66 TU4 TT4 10 7 15
    [(50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem r10_07 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 10 7 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s10_07_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_07_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_07_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_07_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_08_0 : segOK KP4 7159295 2048 66 TU4 TT4 10 8 0
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, false), (50, Kind.TU, 9, false), (50, Kind.TU, 10, false), (50, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem s10_08_1 : segOK KP4 7159295 2048 66 TU4 TT4 10 8 5
    [(50, Kind.TU, 11, false), (50, Kind.TU, 11, false), (50, Kind.TU, 7, true), (50, Kind.TU, 6, true), (50, Kind.TU, 6, true)] = true := by
  decide +kernel

theorem s10_08_2 : segOK KP4 7159295 2048 66 TU4 TT4 10 8 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_08_3 : segOK KP4 7159295 2048 66 TU4 TT4 10 8 15
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, true), (50, Kind.TU, 6, true)] = true := by
  decide +kernel

theorem r10_08 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 10 8 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s10_08_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_08_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_08_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_08_3 (n := 5) rfl ic h.1 (by omega)

theorem s10_09_0 : segOK KP4 7159295 2048 66 TU4 TT4 10 9 0
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, false), (50, Kind.TU, 11, true), (50, Kind.TU, 11, false), (50, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem s10_09_1 : segOK KP4 7159295 2048 66 TU4 TT4 10 9 5
    [(50, Kind.TU, 10, false), (50, Kind.TU, 9, false), (50, Kind.TU, 8, true), (50, Kind.TU, 7, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s10_09_2 : segOK KP4 7159295 2048 66 TU4 TT4 10 9 10
    [(50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem s10_09_3 : segOK KP4 7159295 2048 66 TU4 TT4 10 9 15
    [(50, Kind.TU, 10, true), (50, Kind.TU, 10, true), (50, Kind.TU, 9, true), (50, Kind.TU, 5, true), (50, Kind.TU, 12, true)] = true := by
  decide +kernel

theorem r10_09 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 10 9 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s10_09_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_09_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_09_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s10_09_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C4
