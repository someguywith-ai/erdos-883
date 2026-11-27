import Erdos883.MidCerts.I50000

/-! Box rows `ib ∈ [0, 1]` of column `ia = 1` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r01_00_0 : boxSegOK I mdl 1 0 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r01_00_1 : boxSegOK I mdl 1 0 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 3, true)] = true := by
  decide +kernel

theorem r01_00_2 : boxSegOK I mdl 1 0 10
    [(12, Kind.TU, 8, true), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r01_00_3 : boxSegOK I mdl 1 0 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r01_01_0 : boxSegOK I mdl 1 1 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r01_01_1 : boxSegOK I mdl 1 1 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 3, true), (12, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem r01_01_2 : boxSegOK I mdl 1 1 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r01_01_3 : boxSegOK I mdl 1 1 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col01 : ∀ ib, ib ≤ 1 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 1 ib ic →
    BoxPasses I mdl 1 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r01_00_0) (boxSeg_sound r01_00_1) (boxSeg_sound r01_00_2) (boxSeg_sound r01_00_3), boxRow_of_segs (boxSeg_sound r01_01_0) (boxSeg_sound r01_01_1) (boxSeg_sound r01_01_2) (boxSeg_sound r01_01_3)]

end Erdos883.MidCerts.I50000
