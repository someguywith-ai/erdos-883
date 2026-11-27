import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 3 (`nref = 1616615`), column
`ia = 20`, rows `ib = 10..14`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s20_10_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 10 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_10_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 10 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_10_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 10 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem s20_10_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 10 15
    [(50, Kind.UU, 10, true), (50, Kind.UU, 8, true), (50, Kind.UU, 7, true), (50, Kind.TU, 6, true), (50, Kind.UU, 4, false)] = true := by
  decide +kernel

theorem r20_10 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 10 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_10_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_10_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_10_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_10_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_11_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 11 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_11_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 11 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_11_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 11 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, false)] = true := by
  decide +kernel

theorem s20_11_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 11 15
    [(50, Kind.UU, 9, true), (50, Kind.UU, 8, true), (50, Kind.UU, 7, true), (50, Kind.UU, 5, true), (50, Kind.UU, 5, true)] = true := by
  decide +kernel

theorem r20_11 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 11 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_11_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_11_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_11_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_11_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_12_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 12 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_12_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 12 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_12_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 12 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem s20_12_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 12 15
    [(50, Kind.UU, 9, true), (50, Kind.UU, 8, true), (50, Kind.UU, 7, true), (50, Kind.UU, 5, true), (50, Kind.UU, 4, true)] = true := by
  decide +kernel

theorem r20_12 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 12 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_12_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_12_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_12_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_12_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_13_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 13 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_13_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 13 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_13_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 13 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_13_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 13 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 9, true), (50, Kind.UU, 7, true), (50, Kind.UU, 7, true), (50, Kind.UU, 5, true)] = true := by
  decide +kernel

theorem r20_13 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 13 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_13_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_13_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_13_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_13_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_14_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 14 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_14_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 14 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_14_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 14 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_14_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 14 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 10, true), (50, Kind.UU, 8, true), (50, Kind.UU, 6, true), (50, Kind.UU, 4, true)] = true := by
  decide +kernel

theorem r20_14 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 14 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_14_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_14_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_14_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_14_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C3
