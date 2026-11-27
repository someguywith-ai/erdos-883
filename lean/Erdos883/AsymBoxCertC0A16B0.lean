import Erdos883.AsymBoxCertP0
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 0 (`nref = 81578`), column
`ia = 16`, rows `ib = 0..4`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C0

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s16_00_0 : segOK KP0 81578 256 34 TU0 TT0 16 0 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_00_1 : segOK KP0 81578 256 34 TU0 TT0 16 0 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_00_2 : segOK KP0 81578 256 34 TU0 TT0 16 0 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_00_3 : segOK KP0 81578 256 34 TU0 TT0 16 0 15
    [(50, Kind.TU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 9, true)] = true := by
  decide +kernel

theorem s16_00_4 : segOK KP0 81578 256 34 TU0 TT0 16 0 19
    [(100, Kind.UU, 9, true)] = true := by
  decide +kernel

theorem r16_00 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 16 0 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 19) ∨ (19 ≤ ic ∧ ic < 20) by omega) with h | h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s16_00_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_00_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_00_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_00_3 (n := 4) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_00_4 (n := 1) rfl ic h.1 (by omega)

theorem s16_01_0 : segOK KP0 81578 256 34 TU0 TT0 16 1 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_01_1 : segOK KP0 81578 256 34 TU0 TT0 16 1 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_01_2 : segOK KP0 81578 256 34 TU0 TT0 16 1 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 10, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_01_3 : segOK KP0 81578 256 34 TU0 TT0 16 1 15
    [(50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem r16_01 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 16 1 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s16_01_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_01_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_01_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_01_3 (n := 5) rfl ic h.1 (by omega)

theorem s16_02_0 : segOK KP0 81578 256 34 TU0 TT0 16 2 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_02_1 : segOK KP0 81578 256 34 TU0 TT0 16 2 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_02_2 : segOK KP0 81578 256 34 TU0 TT0 16 2 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 10, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_02_3 : segOK KP0 81578 256 34 TU0 TT0 16 2 15
    [(50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem r16_02 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 16 2 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s16_02_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_02_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_02_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_02_3 (n := 5) rfl ic h.1 (by omega)

theorem s16_03_0 : segOK KP0 81578 256 34 TU0 TT0 16 3 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_03_1 : segOK KP0 81578 256 34 TU0 TT0 16 3 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_03_2 : segOK KP0 81578 256 34 TU0 TT0 16 3 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 11, true), (50, Kind.TU, 10, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_03_3 : segOK KP0 81578 256 34 TU0 TT0 16 3 15
    [(50, Kind.UU, 9, true), (50, Kind.UU, 9, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 6, true)] = true := by
  decide +kernel

theorem r16_03 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 16 3 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s16_03_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_03_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_03_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_03_3 (n := 5) rfl ic h.1 (by omega)

theorem s16_04_0 : segOK KP0 81578 256 34 TU0 TT0 16 4 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_04_1 : segOK KP0 81578 256 34 TU0 TT0 16 4 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_04_2 : segOK KP0 81578 256 34 TU0 TT0 16 4 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 11, true), (50, Kind.UU, 10, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s16_04_3 : segOK KP0 81578 256 34 TU0 TT0 16 4 15
    [(50, Kind.UU, 9, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 6, true), (50, Kind.UU, 5, false)] = true := by
  decide +kernel

theorem r16_04 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 16 4 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s16_04_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_04_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_04_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s16_04_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C0
