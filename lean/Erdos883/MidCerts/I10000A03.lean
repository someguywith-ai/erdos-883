import Erdos883.MidCerts.I10000

/-! Box rows `ib ∈ [0, 3]` of column `ia = 3` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r03_00_0 : boxSegOK I mdl 3 0 0
    [(12, Kind.TU, 3, true), (12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r03_00_1 : boxSegOK I mdl 3 0 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 6, true)] = true := by
  decide +kernel

theorem r03_00_2 : boxSegOK I mdl 3 0 10
    [(12, Kind.TU, 9, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r03_00_3 : boxSegOK I mdl 3 0 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r03_01_0 : boxSegOK I mdl 3 1 0
    [(12, Kind.TU, 3, true), (12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r03_01_1 : boxSegOK I mdl 3 1 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 6, true), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r03_01_2 : boxSegOK I mdl 3 1 10
    [(12, Kind.TU, 10, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r03_01_3 : boxSegOK I mdl 3 1 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r03_02_0 : boxSegOK I mdl 3 2 0
    [(12, Kind.TU, 3, true), (12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r03_02_1 : boxSegOK I mdl 3 2 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 6, true), (12, Kind.TU, 8, true), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r03_02_2 : boxSegOK I mdl 3 2 10
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r03_02_3 : boxSegOK I mdl 3 2 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 0, false), (12, Kind.TU, 0, true)] = true := by
  decide +kernel

theorem r03_03_0 : boxSegOK I mdl 3 3 0
    [(12, Kind.TU, 3, true), (12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r03_03_1 : boxSegOK I mdl 3 3 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 6, true), (12, Kind.TU, 8, true), (12, Kind.TU, 10, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r03_03_2 : boxSegOK I mdl 3 3 10
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r03_03_3 : boxSegOK I mdl 3 3 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 4, false), (12, Kind.TU, 0, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col03 : ∀ ib, ib ≤ 3 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 3 ib ic →
    BoxPasses I mdl 3 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r03_00_0) (boxSeg_sound r03_00_1) (boxSeg_sound r03_00_2) (boxSeg_sound r03_00_3), boxRow_of_segs (boxSeg_sound r03_01_0) (boxSeg_sound r03_01_1) (boxSeg_sound r03_01_2) (boxSeg_sound r03_01_3), boxRow_of_segs (boxSeg_sound r03_02_0) (boxSeg_sound r03_02_1) (boxSeg_sound r03_02_2) (boxSeg_sound r03_02_3), boxRow_of_segs (boxSeg_sound r03_03_0) (boxSeg_sound r03_03_1) (boxSeg_sound r03_03_2) (boxSeg_sound r03_03_3)]

end Erdos883.MidCerts.I10000
