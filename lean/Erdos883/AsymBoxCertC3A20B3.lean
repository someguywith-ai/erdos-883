import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 3 (`nref = 1616615`), column
`ia = 20`, rows `ib = 15..19`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C3

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s20_15_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 15 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_15_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 15 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_15_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 15 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_15_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 15 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 10, true), (50, Kind.UU, 7, true), (50, Kind.UU, 5, true), (50, Kind.UU, 6, true)] = true := by
  decide +kernel

theorem r20_15 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 15 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_15_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_15_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_15_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_15_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_16_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 16 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_16_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 16 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_16_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 16 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_16_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 16 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 8, true), (50, Kind.UU, 5, true)] = true := by
  decide +kernel

theorem r20_16 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 16 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_16_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_16_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_16_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_16_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_17_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 17 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_17_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 17 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_17_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 17 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_17_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 17 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 10, true)] = true := by
  decide +kernel

theorem r20_17 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 17 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_17_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_17_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_17_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_17_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_18_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 18 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_18_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 18 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_18_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 18 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_18_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 18 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem r20_18 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 18 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_18_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_18_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_18_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_18_3 (n := 5) rfl ic h.1 (by omega)

theorem s20_19_0 : segOK KP3 1616615 1024 66 TU3 TT3 20 19 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_19_1 : segOK KP3 1616615 1024 66 TU3 TT3 20 19 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_19_2 : segOK KP3 1616615 1024 66 TU3 TT3 20 19 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s20_19_3 : segOK KP3 1616615 1024 66 TU3 TT3 20 19 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r20_19 : ∀ ic, ic ≤ 19 → BoxP KP3 1616615 1024 66 (gbox 20 19 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat3_ok s20_19_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_19_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_19_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat3_ok s20_19_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C3
