import Erdos883.MidCerts.I25000

/-! Box rows `ib ∈ [0, 7]` of column `ia = 7` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r07_00_0 : boxSegOK I mdl 7 0 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r07_00_1 : boxSegOK I mdl 7 0 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r07_00_2 : boxSegOK I mdl 7 0 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r07_00_3 : boxSegOK I mdl 7 0 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r07_01_0 : boxSegOK I mdl 7 1 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r07_01_1 : boxSegOK I mdl 7 1 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 4, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r07_01_2 : boxSegOK I mdl 7 1 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r07_01_3 : boxSegOK I mdl 7 1 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r07_02_0 : boxSegOK I mdl 7 2 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r07_02_1 : boxSegOK I mdl 7 2 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 3, true), (12, Kind.TU, 9, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r07_02_2 : boxSegOK I mdl 7 2 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r07_02_3 : boxSegOK I mdl 7 2 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, true), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r07_03_0 : boxSegOK I mdl 7 3 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r07_03_1 : boxSegOK I mdl 7 3 5
    [(12, Kind.TU, 2, true), (12, Kind.TU, 3, true), (12, Kind.TU, 5, true), (12, Kind.TU, 11, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r07_03_2 : boxSegOK I mdl 7 3 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r07_03_3 : boxSegOK I mdl 7 3 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, true), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r07_04_0 : boxSegOK I mdl 7 4 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r07_04_1 : boxSegOK I mdl 7 4 5
    [(12, Kind.TU, 3, true), (12, Kind.TU, 4, true), (12, Kind.TU, 11, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r07_04_2 : boxSegOK I mdl 7 4 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r07_04_3 : boxSegOK I mdl 7 4 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, true), (12, Kind.TU, 6, false), (12, Kind.TU, 3, true)] = true := by
  decide +kernel

theorem r07_05_0 : boxSegOK I mdl 7 5 0
    [(12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true)] = true := by
  decide +kernel

theorem r07_05_1 : boxSegOK I mdl 7 5 5
    [(12, Kind.TU, 3, true), (12, Kind.TU, 5, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r07_05_2 : boxSegOK I mdl 7 5 10
    [(12, Kind.TU, 6, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r07_05_3 : boxSegOK I mdl 7 5 15
    [(12, Kind.TU, 7, true), (12, Kind.TU, 7, false), (12, Kind.TU, 6, true), (12, Kind.TU, 4, true), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r07_06_0 : boxSegOK I mdl 7 6 0
    [(12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 3, true)] = true := by
  decide +kernel

theorem r07_06_1 : boxSegOK I mdl 7 6 5
    [(12, Kind.TU, 4, true), (12, Kind.TU, 6, true), (12, Kind.TU, 6, true), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r07_06_2 : boxSegOK I mdl 7 6 10
    [(12, Kind.TU, 7, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r07_06_3 : boxSegOK I mdl 7 6 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 4, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r07_07_0 : boxSegOK I mdl 7 7 0
    [(12, Kind.TU, 2, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem r07_07_1 : boxSegOK I mdl 7 7 5
    [(12, Kind.TU, 6, true), (12, Kind.TU, 7, true), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r07_07_2 : boxSegOK I mdl 7 7 10
    [(12, Kind.TU, 8, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r07_07_3 : boxSegOK I mdl 7 7 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 0, true), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col07 : ∀ ib, ib ≤ 7 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 7 ib ic →
    BoxPasses I mdl 7 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r07_00_0) (boxSeg_sound r07_00_1) (boxSeg_sound r07_00_2) (boxSeg_sound r07_00_3), boxRow_of_segs (boxSeg_sound r07_01_0) (boxSeg_sound r07_01_1) (boxSeg_sound r07_01_2) (boxSeg_sound r07_01_3), boxRow_of_segs (boxSeg_sound r07_02_0) (boxSeg_sound r07_02_1) (boxSeg_sound r07_02_2) (boxSeg_sound r07_02_3), boxRow_of_segs (boxSeg_sound r07_03_0) (boxSeg_sound r07_03_1) (boxSeg_sound r07_03_2) (boxSeg_sound r07_03_3), boxRow_of_segs (boxSeg_sound r07_04_0) (boxSeg_sound r07_04_1) (boxSeg_sound r07_04_2) (boxSeg_sound r07_04_3), boxRow_of_segs (boxSeg_sound r07_05_0) (boxSeg_sound r07_05_1) (boxSeg_sound r07_05_2) (boxSeg_sound r07_05_3), boxRow_of_segs (boxSeg_sound r07_06_0) (boxSeg_sound r07_06_1) (boxSeg_sound r07_06_2) (boxSeg_sound r07_06_3), boxRow_of_segs (boxSeg_sound r07_07_0) (boxSeg_sound r07_07_1) (boxSeg_sound r07_07_2) (boxSeg_sound r07_07_3)]

end Erdos883.MidCerts.I25000
