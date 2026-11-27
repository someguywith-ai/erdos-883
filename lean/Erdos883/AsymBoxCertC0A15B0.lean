import Erdos883.AsymBoxCertP0
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 0 (`nref = 81578`), column
`ia = 15`, rows `ib = 0..4`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C0

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s15_00_0 : segOK KP0 81578 256 34 TU0 TT0 15 0 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_00_1 : segOK KP0 81578 256 34 TU0 TT0 15 0 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_00_2 : segOK KP0 81578 256 34 TU0 TT0 15 0 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s15_00_3 : segOK KP0 81578 256 34 TU0 TT0 15 0 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem r15_00 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 15 0 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s15_00_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_00_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_00_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_00_3 (n := 5) rfl ic h.1 (by omega)

theorem s15_01_0 : segOK KP0 81578 256 34 TU0 TT0 15 1 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_01_1 : segOK KP0 81578 256 34 TU0 TT0 15 1 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_01_2 : segOK KP0 81578 256 34 TU0 TT0 15 1 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem s15_01_3 : segOK KP0 81578 256 34 TU0 TT0 15 1 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem s15_01_4 : segOK KP0 81578 256 34 TU0 TT0 15 1 19
    [(100, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem r15_01 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 15 1 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 19) ∨ (19 ≤ ic ∧ ic < 20) by omega) with h | h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s15_01_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_01_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_01_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_01_3 (n := 4) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_01_4 (n := 1) rfl ic h.1 (by omega)

theorem s15_02_0 : segOK KP0 81578 256 34 TU0 TT0 15 2 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_02_1 : segOK KP0 81578 256 34 TU0 TT0 15 2 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_02_2 : segOK KP0 81578 256 34 TU0 TT0 15 2 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem s15_02_3 : segOK KP0 81578 256 34 TU0 TT0 15 2 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 5, true)] = true := by
  decide +kernel

theorem r15_02 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 15 2 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s15_02_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_02_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_02_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_02_3 (n := 5) rfl ic h.1 (by omega)

theorem s15_03_0 : segOK KP0 81578 256 34 TU0 TT0 15 3 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_03_1 : segOK KP0 81578 256 34 TU0 TT0 15 3 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_03_2 : segOK KP0 81578 256 34 TU0 TT0 15 3 10
    [(50, Kind.UU, 12, true), (50, Kind.TU, 10, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem s15_03_3 : segOK KP0 81578 256 34 TU0 TT0 15 3 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 5, false), (50, Kind.UU, 4, false)] = true := by
  decide +kernel

theorem r15_03 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 15 3 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s15_03_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_03_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_03_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_03_3 (n := 5) rfl ic h.1 (by omega)

theorem s15_04_0 : segOK KP0 81578 256 34 TU0 TT0 15 4 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_04_1 : segOK KP0 81578 256 34 TU0 TT0 15 4 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s15_04_2 : segOK KP0 81578 256 34 TU0 TT0 15 4 10
    [(50, Kind.UU, 12, true), (50, Kind.TU, 10, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 11, true)] = true := by
  decide +kernel

theorem s15_04_3 : segOK KP0 81578 256 34 TU0 TT0 15 4 15
    [(50, Kind.UU, 11, true), (50, Kind.UU, 11, true), (50, Kind.UU, 5, true), (50, Kind.UU, 5, false), (50, Kind.UU, 4, true)] = true := by
  decide +kernel

theorem r15_04 : ∀ ic, ic ≤ 19 → BoxP KP0 81578 256 34 (gbox 15 4 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat0_ok s15_04_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_04_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_04_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat0_ok s15_04_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C0
