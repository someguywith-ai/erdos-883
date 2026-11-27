import Erdos883.AsymBoxCertP4
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 4 (`nref = 7159295`), column
`ia = 12`, rows `ib = 10..12`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s12_10_0 : segOK KP4 7159295 2048 66 TU4 TT4 12 10 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s12_10_1 : segOK KP4 7159295 2048 66 TU4 TT4 12 10 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 11, false), (50, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem s12_10_2 : segOK KP4 7159295 2048 66 TU4 TT4 12 10 10
    [(50, Kind.TU, 8, false), (50, Kind.UU, 7, false), (50, Kind.UU, 7, true), (50, Kind.UU, 6, true), (50, Kind.UU, 6, true)] = true := by
  decide +kernel

theorem s12_10_3 : segOK KP4 7159295 2048 66 TU4 TT4 12 10 15
    [(50, Kind.UU, 5, true), (50, Kind.UU, 5, true), (50, Kind.UU, 2, true), (50, Kind.UU, 0, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r12_10 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 12 10 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s12_10_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_10_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_10_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_10_3 (n := 5) rfl ic h.1 (by omega)

theorem s12_11_0 : segOK KP4 7159295 2048 66 TU4 TT4 12 11 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s12_11_1 : segOK KP4 7159295 2048 66 TU4 TT4 12 11 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem s12_11_2 : segOK KP4 7159295 2048 66 TU4 TT4 12 11 10
    [(50, Kind.TU, 9, true), (50, Kind.TU, 7, true), (50, Kind.UU, 7, true), (50, Kind.UU, 7, true), (50, Kind.UU, 6, true)] = true := by
  decide +kernel

theorem s12_11_3 : segOK KP4 7159295 2048 66 TU4 TT4 12 11 15
    [(50, Kind.UU, 5, true), (50, Kind.UU, 4, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r12_11 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 12 11 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s12_11_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_11_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_11_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_11_3 (n := 5) rfl ic h.1 (by omega)

theorem s12_12_0 : segOK KP4 7159295 2048 66 TU4 TT4 12 12 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s12_12_1 : segOK KP4 7159295 2048 66 TU4 TT4 12 12 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s12_12_2 : segOK KP4 7159295 2048 66 TU4 TT4 12 12 10
    [(50, Kind.TU, 9, false), (50, Kind.UU, 8, false), (50, Kind.UU, 7, true), (50, Kind.UU, 6, true), (50, Kind.UU, 6, true)] = true := by
  decide +kernel

theorem s12_12_3 : segOK KP4 7159295 2048 66 TU4 TT4 12 12 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r12_12 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 12 12 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s12_12_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_12_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_12_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s12_12_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C4
