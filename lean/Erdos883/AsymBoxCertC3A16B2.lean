import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 3 (`nref = 1616615`), column
`ia = 16`, rows `ib = 10..14`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s16_10_0 : segOK KP3 1616615 1024 66 TU3 TT3 16 10 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_10_1 : segOK KP3 1616615 1024 66 TU3 TT3 16 10 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_10_2 : segOK KP3 1616615 1024 66 TU3 TT3 16 10 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 8, true)] = true := by
  decide +kernel

theorem s16_10_3 : segOK KP3 1616615 1024 66 TU3 TT3 16 10 15
    [(50, Kind.UU, 7, true), (50, Kind.UU, 6, true), (50, Kind.UU, 5, true), (50, Kind.UU, 5, true), (50, Kind.UU, 4, true)] = true := by
  decide +kernel

theorem r16_10 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 16 10 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s16_10_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_10_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_10_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_10_3 (n := 5) rfl ic h.1 (by omega)

theorem s16_11_0 : segOK KP3 1616615 1024 66 TU3 TT3 16 11 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_11_1 : segOK KP3 1616615 1024 66 TU3 TT3 16 11 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_11_2 : segOK KP3 1616615 1024 66 TU3 TT3 16 11 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, false), (50, Kind.UU, 10, false), (50, Kind.UU, 9, true), (50, Kind.UU, 7, true)] = true := by
  decide +kernel

theorem s16_11_3 : segOK KP3 1616615 1024 66 TU3 TT3 16 11 15
    [(50, Kind.UU, 6, false), (50, Kind.UU, 6, true), (50, Kind.UU, 5, false), (50, Kind.UU, 4, true), (50, Kind.UU, 3, true)] = true := by
  decide +kernel

theorem r16_11 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 16 11 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s16_11_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_11_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_11_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_11_3 (n := 5) rfl ic h.1 (by omega)

theorem s16_12_0 : segOK KP3 1616615 1024 66 TU3 TT3 16 12 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_12_1 : segOK KP3 1616615 1024 66 TU3 TT3 16 12 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_12_2 : segOK KP3 1616615 1024 66 TU3 TT3 16 12 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 10, false), (50, Kind.UU, 9, true), (50, Kind.UU, 8, true)] = true := by
  decide +kernel

theorem s16_12_3 : segOK KP3 1616615 1024 66 TU3 TT3 16 12 15
    [(50, Kind.UU, 6, true), (50, Kind.UU, 5, true), (50, Kind.UU, 5, true), (50, Kind.UU, 4, true), (50, Kind.UU, 2, true)] = true := by
  decide +kernel

theorem r16_12 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 16 12 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s16_12_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_12_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_12_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_12_3 (n := 5) rfl ic h.1 (by omega)

theorem s16_13_0 : segOK KP3 1616615 1024 66 TU3 TT3 16 13 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_13_1 : segOK KP3 1616615 1024 66 TU3 TT3 16 13 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_13_2 : segOK KP3 1616615 1024 66 TU3 TT3 16 13 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 10, true), (50, Kind.UU, 8, true)] = true := by
  decide +kernel

theorem s16_13_3 : segOK KP3 1616615 1024 66 TU3 TT3 16 13 15
    [(50, Kind.UU, 6, false), (50, Kind.UU, 5, false), (50, Kind.UU, 4, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r16_13 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 16 13 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s16_13_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_13_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_13_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_13_3 (n := 5) rfl ic h.1 (by omega)

theorem s16_14_0 : segOK KP3 1616615 1024 66 TU3 TT3 16 14 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_14_1 : segOK KP3 1616615 1024 66 TU3 TT3 16 14 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_14_2 : segOK KP3 1616615 1024 66 TU3 TT3 16 14 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 8, false)] = true := by
  decide +kernel

theorem s16_14_3 : segOK KP3 1616615 1024 66 TU3 TT3 16 14 15
    [(50, Kind.UU, 6, true), (50, Kind.UU, 5, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r16_14 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 16 14 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s16_14_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_14_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_14_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s16_14_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C3
