import Erdos883.AsymBoxCertP4
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 4 (`nref = 7159295`), column
`ia = 18`, rows `ib = 0..4`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s18_00_0 : segOK KP4 7159295 2048 66 TU4 TT4 18 0 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_00_1 : segOK KP4 7159295 2048 66 TU4 TT4 18 0 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_00_2 : segOK KP4 7159295 2048 66 TU4 TT4 18 0 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_00_3 : segOK KP4 7159295 2048 66 TU4 TT4 18 0 15
    [(50, Kind.UU, 12, true), (50, Kind.TU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem r18_00 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 18 0 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s18_00_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_00_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_00_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_00_3 (n := 5) rfl ic h.1 (by omega)

theorem s18_01_0 : segOK KP4 7159295 2048 66 TU4 TT4 18 1 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_01_1 : segOK KP4 7159295 2048 66 TU4 TT4 18 1 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_01_2 : segOK KP4 7159295 2048 66 TU4 TT4 18 1 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_01_3 : segOK KP4 7159295 2048 66 TU4 TT4 18 1 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem r18_01 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 18 1 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s18_01_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_01_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_01_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_01_3 (n := 5) rfl ic h.1 (by omega)

theorem s18_02_0 : segOK KP4 7159295 2048 66 TU4 TT4 18 2 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_02_1 : segOK KP4 7159295 2048 66 TU4 TT4 18 2 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_02_2 : segOK KP4 7159295 2048 66 TU4 TT4 18 2 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_02_3 : segOK KP4 7159295 2048 66 TU4 TT4 18 2 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem r18_02 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 18 2 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s18_02_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_02_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_02_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_02_3 (n := 5) rfl ic h.1 (by omega)

theorem s18_03_0 : segOK KP4 7159295 2048 66 TU4 TT4 18 3 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_03_1 : segOK KP4 7159295 2048 66 TU4 TT4 18 3 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_03_2 : segOK KP4 7159295 2048 66 TU4 TT4 18 3 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_03_3 : segOK KP4 7159295 2048 66 TU4 TT4 18 3 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem r18_03 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 18 3 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s18_03_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_03_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_03_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_03_3 (n := 5) rfl ic h.1 (by omega)

theorem s18_04_0 : segOK KP4 7159295 2048 66 TU4 TT4 18 4 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_04_1 : segOK KP4 7159295 2048 66 TU4 TT4 18 4 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_04_2 : segOK KP4 7159295 2048 66 TU4 TT4 18 4 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s18_04_3 : segOK KP4 7159295 2048 66 TU4 TT4 18 4 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem r18_04 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 18 4 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s18_04_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_04_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_04_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s18_04_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C4
