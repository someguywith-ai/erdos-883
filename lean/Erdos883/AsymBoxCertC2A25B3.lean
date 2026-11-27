import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertS

/-! BoxCertificates (G5, `agents/g5/gen/gencert.py`): plateau 2 (`nref = 1113959`), column
`ia = 25`, rows `ib = 15..19`. Hints `(M, kind, jj, orientation)` from the compiled
evaluation of the checker (`agents/g5/eval/keval kmin`). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymBoxCert.C2

open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

theorem s25_15_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 15 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_15_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 15 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_15_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 15 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_15_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 15 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_15 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 15 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_15_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_15_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_15_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_15_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_16_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 16 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_16_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 16 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_16_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 16 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_16_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 16 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_16 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 16 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_16_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_16_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_16_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_16_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_17_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 17 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_17_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 17 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_17_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 17 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_17_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 17 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_17 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 17 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_17_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_17_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_17_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_17_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_18_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 18 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_18_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 18 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_18_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 18 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_18_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 18 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_18 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 18 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_18_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_18_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_18_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_18_3 (n := 5) rfl ic h.1 (by omega)

theorem s25_19_0 : segOK KP2 1113959 1024 34 TU2 TT2 25 19 0
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_19_1 : segOK KP2 1113959 1024 34 TU2 TT2 25 19 5
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_19_2 : segOK KP2 1113959 1024 34 TU2 TT2 25 19 10
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem s25_19_3 : segOK KP2 1113959 1024 34 TU2 TT2 25 19 15
    [(50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true), (50, Kind.UU, 12, true)] = true := by
  decide +kernel

theorem r25_19 : ∀ ic, ic ≤ 19 → BoxP KP2 1113959 1024 34 (gbox 25 19 ic) := by
  intro ic hic
  rcases (show (0 ≤ ic ∧ ic < 5) ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ (15 ≤ ic ∧ ic < 20) by omega) with h | h | h | h
  · exact segOK_sound rfl rfl plat2_ok s25_19_0 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_19_1 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_19_2 (n := 5) rfl ic h.1 (by omega)
  · exact segOK_sound rfl rfl plat2_ok s25_19_3 (n := 5) rfl ic h.1 (by omega)

end Erdos883.AsymBoxCert.C2
