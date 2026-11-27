import Erdos883.MidCerts.I25000

/-! Box rows `ib ∈ [0, 5]` of column `ia = 5` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r05_00_0 : boxSegOK I mdl 5 0 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r05_00_1 : boxSegOK I mdl 5 0 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 2, true), (12, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem r05_00_2 : boxSegOK I mdl 5 0 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r05_00_3 : boxSegOK I mdl 5 0 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r05_01_0 : boxSegOK I mdl 5 1 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r05_01_1 : boxSegOK I mdl 5 1 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 6, true), (12, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem r05_01_2 : boxSegOK I mdl 5 1 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r05_01_3 : boxSegOK I mdl 5 1 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 3, false)] = true := by
  decide +kernel

theorem r05_02_0 : boxSegOK I mdl 5 2 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r05_02_1 : boxSegOK I mdl 5 2 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 5, true), (12, Kind.TU, 9, true), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r05_02_2 : boxSegOK I mdl 5 2 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r05_02_3 : boxSegOK I mdl 5 2 15
    [(12, Kind.TU, 12, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false), (12, Kind.TU, 4, true), (12, Kind.TU, 2, false)] = true := by
  decide +kernel

theorem r05_03_0 : boxSegOK I mdl 5 3 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r05_03_1 : boxSegOK I mdl 5 3 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 5, true), (12, Kind.TU, 9, true), (12, Kind.TU, 10, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r05_03_2 : boxSegOK I mdl 5 3 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false)] = true := by
  decide +kernel

theorem r05_03_3 : boxSegOK I mdl 5 3 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, true), (12, Kind.TU, 3, true), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r05_04_0 : boxSegOK I mdl 5 4 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r05_04_1 : boxSegOK I mdl 5 4 5
    [(12, Kind.TU, 1, true), (12, Kind.TU, 8, true), (12, Kind.TU, 10, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r05_04_2 : boxSegOK I mdl 5 4 10
    [(12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 12, false), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r05_04_3 : boxSegOK I mdl 5 4 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 6, true), (12, Kind.TU, 5, false), (12, Kind.TU, 0, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r05_05_0 : boxSegOK I mdl 5 5 0
    [(12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true), (12, Kind.TU, 1, true)] = true := by
  decide +kernel

theorem r05_05_1 : boxSegOK I mdl 5 5 5
    [(12, Kind.TU, 3, true), (12, Kind.TU, 10, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r05_05_2 : boxSegOK I mdl 5 5 10
    [(12, Kind.TU, 12, false), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r05_05_3 : boxSegOK I mdl 5 5 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 1, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col05 : ∀ ib, ib ≤ 5 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 5 ib ic →
    BoxPasses I mdl 5 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r05_00_0) (boxSeg_sound r05_00_1) (boxSeg_sound r05_00_2) (boxSeg_sound r05_00_3), boxRow_of_segs (boxSeg_sound r05_01_0) (boxSeg_sound r05_01_1) (boxSeg_sound r05_01_2) (boxSeg_sound r05_01_3), boxRow_of_segs (boxSeg_sound r05_02_0) (boxSeg_sound r05_02_1) (boxSeg_sound r05_02_2) (boxSeg_sound r05_02_3), boxRow_of_segs (boxSeg_sound r05_03_0) (boxSeg_sound r05_03_1) (boxSeg_sound r05_03_2) (boxSeg_sound r05_03_3), boxRow_of_segs (boxSeg_sound r05_04_0) (boxSeg_sound r05_04_1) (boxSeg_sound r05_04_2) (boxSeg_sound r05_04_3), boxRow_of_segs (boxSeg_sound r05_05_0) (boxSeg_sound r05_05_1) (boxSeg_sound r05_05_2) (boxSeg_sound r05_05_3)]

end Erdos883.MidCerts.I25000
