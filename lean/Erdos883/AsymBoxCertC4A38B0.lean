import Erdos883.AsymBoxCertP4
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 4 (`nref = 7159295`), column
`ia = 38`, rows `ib = 0..4`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s38_00_0 : segOK KP4 7159295 2048 66 TU4 TT4 38 0 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_00_1 : segOK KP4 7159295 2048 66 TU4 TT4 38 0 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_00_2 : segOK KP4 7159295 2048 66 TU4 TT4 38 0 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_00_3 : segOK KP4 7159295 2048 66 TU4 TT4 38 0 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r38_00 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 38 0 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s38_00_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_00_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_00_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_00_3 (n := 5) rfl ic h.1 (by omega)

theorem s38_01_0 : segOK KP4 7159295 2048 66 TU4 TT4 38 1 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_01_1 : segOK KP4 7159295 2048 66 TU4 TT4 38 1 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_01_2 : segOK KP4 7159295 2048 66 TU4 TT4 38 1 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_01_3 : segOK KP4 7159295 2048 66 TU4 TT4 38 1 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r38_01 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 38 1 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s38_01_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_01_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_01_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_01_3 (n := 5) rfl ic h.1 (by omega)

theorem s38_02_0 : segOK KP4 7159295 2048 66 TU4 TT4 38 2 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_02_1 : segOK KP4 7159295 2048 66 TU4 TT4 38 2 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_02_2 : segOK KP4 7159295 2048 66 TU4 TT4 38 2 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_02_3 : segOK KP4 7159295 2048 66 TU4 TT4 38 2 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r38_02 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 38 2 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s38_02_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_02_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_02_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_02_3 (n := 5) rfl ic h.1 (by omega)

theorem s38_03_0 : segOK KP4 7159295 2048 66 TU4 TT4 38 3 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_03_1 : segOK KP4 7159295 2048 66 TU4 TT4 38 3 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_03_2 : segOK KP4 7159295 2048 66 TU4 TT4 38 3 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_03_3 : segOK KP4 7159295 2048 66 TU4 TT4 38 3 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r38_03 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 38 3 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s38_03_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_03_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_03_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_03_3 (n := 5) rfl ic h.1 (by omega)

theorem s38_04_0 : segOK KP4 7159295 2048 66 TU4 TT4 38 4 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_04_1 : segOK KP4 7159295 2048 66 TU4 TT4 38 4 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_04_2 : segOK KP4 7159295 2048 66 TU4 TT4 38 4 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s38_04_3 : segOK KP4 7159295 2048 66 TU4 TT4 38 4 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r38_04 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 38 4 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s38_04_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_04_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_04_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s38_04_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C4
