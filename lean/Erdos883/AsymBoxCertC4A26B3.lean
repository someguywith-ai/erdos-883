import Erdos883.AsymBoxCertP4
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 4 (`nref = 7159295`), column
`ia = 26`, rows `ib = 15..19`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C4

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s26_15_0 : segOK KP4 7159295 2048 66 TU4 TT4 26 15 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_15_1 : segOK KP4 7159295 2048 66 TU4 TT4 26 15 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_15_2 : segOK KP4 7159295 2048 66 TU4 TT4 26 15 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_15_3 : segOK KP4 7159295 2048 66 TU4 TT4 26 15 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r26_15 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 26 15 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s26_15_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_15_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_15_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_15_3 (n := 5) rfl ic h.1 (by omega)

theorem s26_16_0 : segOK KP4 7159295 2048 66 TU4 TT4 26 16 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_16_1 : segOK KP4 7159295 2048 66 TU4 TT4 26 16 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_16_2 : segOK KP4 7159295 2048 66 TU4 TT4 26 16 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_16_3 : segOK KP4 7159295 2048 66 TU4 TT4 26 16 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r26_16 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 26 16 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s26_16_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_16_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_16_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_16_3 (n := 5) rfl ic h.1 (by omega)

theorem s26_17_0 : segOK KP4 7159295 2048 66 TU4 TT4 26 17 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_17_1 : segOK KP4 7159295 2048 66 TU4 TT4 26 17 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_17_2 : segOK KP4 7159295 2048 66 TU4 TT4 26 17 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_17_3 : segOK KP4 7159295 2048 66 TU4 TT4 26 17 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r26_17 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 26 17 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s26_17_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_17_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_17_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_17_3 (n := 5) rfl ic h.1 (by omega)

theorem s26_18_0 : segOK KP4 7159295 2048 66 TU4 TT4 26 18 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_18_1 : segOK KP4 7159295 2048 66 TU4 TT4 26 18 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_18_2 : segOK KP4 7159295 2048 66 TU4 TT4 26 18 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_18_3 : segOK KP4 7159295 2048 66 TU4 TT4 26 18 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r26_18 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 26 18 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s26_18_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_18_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_18_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_18_3 (n := 5) rfl ic h.1 (by omega)

theorem s26_19_0 : segOK KP4 7159295 2048 66 TU4 TT4 26 19 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_19_1 : segOK KP4 7159295 2048 66 TU4 TT4 26 19 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_19_2 : segOK KP4 7159295 2048 66 TU4 TT4 26 19 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s26_19_3 : segOK KP4 7159295 2048 66 TU4 TT4 26 19 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r26_19 : ∀ ic, ic ≤ 19 → BoxP KP4 7159295 2048 66 (gbox 26 19 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat4_ok s26_19_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_19_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_19_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat4_ok s26_19_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C4
