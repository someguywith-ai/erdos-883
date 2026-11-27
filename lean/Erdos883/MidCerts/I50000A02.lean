import Erdos883.MidCerts.I50000

/-! Box rows `ib ∈ [0, 2]` of column `ia = 2` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r02_00_0 : boxSegOK I mdl 2 0 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r02_00_1 : boxSegOK I mdl 2 0 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 5, true)] = true := by
  decide +kernel

theorem r02_00_2 : boxSegOK I mdl 2 0 10
    [(12, Kind.TU, 9, true), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r02_00_3 : boxSegOK I mdl 2 0 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r02_01_0 : boxSegOK I mdl 2 1 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r02_01_1 : boxSegOK I mdl 2 1 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 5, true), (12, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem r02_01_2 : boxSegOK I mdl 2 1 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r02_01_3 : boxSegOK I mdl 2 1 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r02_02_0 : boxSegOK I mdl 2 2 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r02_02_1 : boxSegOK I mdl 2 2 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 4, true), (12, Kind.TU, 9, true), (12, Kind.TU, 11, true)] = true := by
  decide +kernel

theorem r02_02_2 : boxSegOK I mdl 2 2 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r02_02_3 : boxSegOK I mdl 2 2 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col02 : ∀ ib, ib ≤ 2 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 2 ib ic →
    BoxPasses I mdl 2 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r02_00_0) (boxSeg_sound r02_00_1) (boxSeg_sound r02_00_2) (boxSeg_sound r02_00_3), boxRow_of_segs (boxSeg_sound r02_01_0) (boxSeg_sound r02_01_1) (boxSeg_sound r02_01_2) (boxSeg_sound r02_01_3), boxRow_of_segs (boxSeg_sound r02_02_0) (boxSeg_sound r02_02_1) (boxSeg_sound r02_02_2) (boxSeg_sound r02_02_3)]

end Erdos883.MidCerts.I50000
