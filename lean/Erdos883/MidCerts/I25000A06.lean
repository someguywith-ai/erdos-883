import Erdos883.MidCerts.I25000

/-! Box rows `ib ∈ [0, 6]` of column `ia = 6` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r06_00_0 : boxSegOK I mdl 6 0 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r06_00_1 : boxSegOK I mdl 6 0 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 8, true)] = true := by
  decide +kernel

theorem r06_00_2 : boxSegOK I mdl 6 0 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r06_00_3 : boxSegOK I mdl 6 0 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r06_01_0 : boxSegOK I mdl 6 1 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r06_01_1 : boxSegOK I mdl 6 1 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 5, true), (12, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem r06_01_2 : boxSegOK I mdl 6 1 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r06_01_3 : boxSegOK I mdl 6 1 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 5, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r06_02_0 : boxSegOK I mdl 6 2 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r06_02_1 : boxSegOK I mdl 6 2 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 5, true), (12, Kind.TU, 9, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r06_02_2 : boxSegOK I mdl 6 2 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r06_02_3 : boxSegOK I mdl 6 2 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false), (12, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r06_03_0 : boxSegOK I mdl 6 3 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r06_03_1 : boxSegOK I mdl 6 3 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 3, true), (12, Kind.TU, 8, true), (12, Kind.TU, 11, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r06_03_2 : boxSegOK I mdl 6 3 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r06_03_3 : boxSegOK I mdl 6 3 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 6, true), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false), (12, Kind.TU, 3, false)] = true := by
  decide +kernel

theorem r06_04_0 : boxSegOK I mdl 6 4 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r06_04_1 : boxSegOK I mdl 6 4 5
    [(12, Kind.TU, 2, true), (12, Kind.TU, 4, true), (12, Kind.TU, 11, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r06_04_2 : boxSegOK I mdl 6 4 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r06_04_3 : boxSegOK I mdl 6 4 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 6, true), (12, Kind.TU, 6, false), (12, Kind.TU, 4, true), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r06_05_0 : boxSegOK I mdl 6 5 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r06_05_1 : boxSegOK I mdl 6 5 5
    [(12, Kind.TU, 3, true), (12, Kind.TU, 10, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r06_05_2 : boxSegOK I mdl 6 5 10
    [(12, Kind.TU, 6, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r06_05_3 : boxSegOK I mdl 6 5 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 5, true), (12, Kind.TU, 0, true), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r06_06_0 : boxSegOK I mdl 6 6 0
    [(12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true)] = true := by
  decide +kernel

theorem r06_06_1 : boxSegOK I mdl 6 6 5
    [(12, Kind.TU, 4, true), (12, Kind.TU, 11, true), (12, Kind.TU, 5, false), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r06_06_2 : boxSegOK I mdl 6 6 10
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r06_06_3 : boxSegOK I mdl 6 6 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 4, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col06 : ∀ ib, ib ≤ 6 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 6 ib ic →
    BoxPasses I mdl 6 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r06_00_0) (boxSeg_sound r06_00_1) (boxSeg_sound r06_00_2) (boxSeg_sound r06_00_3), boxRow_of_segs (boxSeg_sound r06_01_0) (boxSeg_sound r06_01_1) (boxSeg_sound r06_01_2) (boxSeg_sound r06_01_3), boxRow_of_segs (boxSeg_sound r06_02_0) (boxSeg_sound r06_02_1) (boxSeg_sound r06_02_2) (boxSeg_sound r06_02_3), boxRow_of_segs (boxSeg_sound r06_03_0) (boxSeg_sound r06_03_1) (boxSeg_sound r06_03_2) (boxSeg_sound r06_03_3), boxRow_of_segs (boxSeg_sound r06_04_0) (boxSeg_sound r06_04_1) (boxSeg_sound r06_04_2) (boxSeg_sound r06_04_3), boxRow_of_segs (boxSeg_sound r06_05_0) (boxSeg_sound r06_05_1) (boxSeg_sound r06_05_2) (boxSeg_sound r06_05_3), boxRow_of_segs (boxSeg_sound r06_06_0) (boxSeg_sound r06_06_1) (boxSeg_sound r06_06_2) (boxSeg_sound r06_06_3)]

end Erdos883.MidCerts.I25000
