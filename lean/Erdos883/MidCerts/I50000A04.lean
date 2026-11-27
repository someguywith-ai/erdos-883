import Erdos883.MidCerts.I50000

/-! Box rows `ib ∈ [0, 4]` of column `ia = 4` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r04_00_0 : boxSegOK I mdl 4 0 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r04_00_1 : boxSegOK I mdl 4 0 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 4, true), (12, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem r04_00_2 : boxSegOK I mdl 4 0 10
    [(12, Kind.TU, 10, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r04_00_3 : boxSegOK I mdl 4 0 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r04_01_0 : boxSegOK I mdl 4 1 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r04_01_1 : boxSegOK I mdl 4 1 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 3, true), (12, Kind.TU, 8, true), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r04_01_2 : boxSegOK I mdl 4 1 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r04_01_3 : boxSegOK I mdl 4 1 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 4, false), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r04_02_0 : boxSegOK I mdl 4 2 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r04_02_1 : boxSegOK I mdl 4 2 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 3, true), (12, Kind.TU, 8, true), (12, Kind.TU, 10, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r04_02_2 : boxSegOK I mdl 4 2 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r04_02_3 : boxSegOK I mdl 4 2 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 5, false), (12, Kind.TU, 3, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r04_03_0 : boxSegOK I mdl 4 3 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem r04_03_1 : boxSegOK I mdl 4 3 5
    [(12, Kind.TU, 6, true), (12, Kind.TU, 9, true), (12, Kind.TU, 10, true), (12, Kind.TU, 11, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r04_03_2 : boxSegOK I mdl 4 3 10
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 5, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r04_03_3 : boxSegOK I mdl 4 3 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 4, false), (12, Kind.TU, 0, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r04_04_0 : boxSegOK I mdl 4 4 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r04_04_1 : boxSegOK I mdl 4 4 5
    [(12, Kind.TU, 5, true), (12, Kind.TU, 9, true), (12, Kind.TU, 10, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r04_04_2 : boxSegOK I mdl 4 4 10
    [(12, Kind.TU, 12, false), (12, Kind.TU, 5, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r04_04_3 : boxSegOK I mdl 4 4 15
    [(12, Kind.TU, 6, false), (12, Kind.TU, 5, false), (12, Kind.TU, 1, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col04 : ∀ ib, ib ≤ 4 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 4 ib ic →
    BoxPasses I mdl 4 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r04_00_0) (boxSeg_sound r04_00_1) (boxSeg_sound r04_00_2) (boxSeg_sound r04_00_3), boxRow_of_segs (boxSeg_sound r04_01_0) (boxSeg_sound r04_01_1) (boxSeg_sound r04_01_2) (boxSeg_sound r04_01_3), boxRow_of_segs (boxSeg_sound r04_02_0) (boxSeg_sound r04_02_1) (boxSeg_sound r04_02_2) (boxSeg_sound r04_02_3), boxRow_of_segs (boxSeg_sound r04_03_0) (boxSeg_sound r04_03_1) (boxSeg_sound r04_03_2) (boxSeg_sound r04_03_3), boxRow_of_segs (boxSeg_sound r04_04_0) (boxSeg_sound r04_04_1) (boxSeg_sound r04_04_2) (boxSeg_sound r04_04_3)]

end Erdos883.MidCerts.I50000
