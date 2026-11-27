import Erdos883.MidCerts.I04801

/-! Box rows of column `ia = 9` on `[4801, 6544]` (F1, agents/f1/gen_mid.py). Hints: the smallest
passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I04801

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r09_00_0 : boxSegOK I mdl 9 0 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_00_1 : boxSegOK I mdl 9 0 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 2, true), (12, Kind.TU, 3, true)] = true := by
  decide +kernel

theorem r09_00_2 : boxSegOK I mdl 9 0 10
    [(12, Kind.TU, 5, true), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r09_00_3 : boxSegOK I mdl 9 0 15
    [(12, Kind.TU, 4, false), (12, Kind.TU, 4, false), (12, Kind.TU, 3, false), (12, Kind.TU, 1, true), (25, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r09_01_0 : boxSegOK I mdl 9 1 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_01_1 : boxSegOK I mdl 9 1 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 3, true), (12, Kind.TU, 4, true)] = true := by
  decide +kernel

theorem r09_01_2 : boxSegOK I mdl 9 1 10
    [(12, Kind.TU, 7, true), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r09_01_3 : boxSegOK I mdl 9 1 15
    [(12, Kind.TU, 5, false), (12, Kind.TU, 4, false), (12, Kind.TU, 2, true), (12, Kind.TU, 0, true), (25, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r09_02_0 : boxSegOK I mdl 9 2 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_02_1 : boxSegOK I mdl 9 2 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 4, true), (12, Kind.TU, 5, true)] = true := by
  decide +kernel

theorem r09_02_2 : boxSegOK I mdl 9 2 10
    [(12, Kind.TU, 7, false), (12, Kind.TU, 11, false), (12, Kind.TU, 7, false), (12, Kind.TU, 5, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r09_02_3 : boxSegOK I mdl 9 2 15
    [(12, Kind.TU, 5, false), (12, Kind.TU, 4, true), (12, Kind.TU, 2, true), (25, Kind.TU, 6, false), (25, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r09_03_0 : boxSegOK I mdl 9 3 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_03_1 : boxSegOK I mdl 9 3 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 5, true), (12, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem r09_03_2 : boxSegOK I mdl 9 3 10
    [(12, Kind.TU, 7, false), (12, Kind.TU, 11, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r09_03_3 : boxSegOK I mdl 9 3 15
    [(12, Kind.TU, 5, false), (12, Kind.TU, 3, true), (12, Kind.TU, 0, true), (25, Kind.TU, 6, false), (25, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r09_04_0 : boxSegOK I mdl 9 4 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_04_1 : boxSegOK I mdl 9 4 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem r09_04_2 : boxSegOK I mdl 9 4 10
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r09_04_3 : boxSegOK I mdl 9 4 15
    [(12, Kind.TU, 5, false), (12, Kind.TU, 2, true), (25, Kind.TU, 6, false), (25, Kind.TU, 5, true), (25, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r09_05_0 : boxSegOK I mdl 9 5 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_05_1 : boxSegOK I mdl 9 5 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 7, true)] = true := by
  decide +kernel

theorem r09_05_2 : boxSegOK I mdl 9 5 10
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 8, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r09_05_3 : boxSegOK I mdl 9 5 15
    [(12, Kind.TU, 4, false), (12, Kind.TU, 0, false), (25, Kind.TU, 6, false), (25, Kind.TU, 6, false), (25, Kind.TU, 5, true)] = true := by
  decide +kernel

theorem r09_06_0 : boxSegOK I mdl 9 6 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_06_1 : boxSegOK I mdl 9 6 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r09_06_2 : boxSegOK I mdl 9 6 10
    [(12, Kind.TU, 7, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r09_06_3 : boxSegOK I mdl 9 6 15
    [(12, Kind.TU, 2, false), (25, Kind.TU, 7, false), (25, Kind.TU, 7, false), (25, Kind.TU, 6, false), (25, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r09_07_0 : boxSegOK I mdl 9 7 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_07_1 : boxSegOK I mdl 9 7 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r09_07_2 : boxSegOK I mdl 9 7 10
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r09_07_3 : boxSegOK I mdl 9 7 15
    [(12, Kind.TU, 0, true), (25, Kind.TU, 8, false), (25, Kind.TU, 7, false), (25, Kind.TU, 5, false), (25, Kind.TU, 2, false)] = true := by
  decide +kernel

theorem r09_08_0 : boxSegOK I mdl 9 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_08_1 : boxSegOK I mdl 9 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r09_08_2 : boxSegOK I mdl 9 8 10
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 6, false), (12, Kind.TU, 3, false)] = true := by
  decide +kernel

theorem r09_08_3 : boxSegOK I mdl 9 8 15
    [(25, Kind.TU, 8, false), (25, Kind.TU, 7, false), (25, Kind.TU, 7, false), (25, Kind.TU, 5, false), (25, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r09_09_0 : boxSegOK I mdl 9 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_09_1 : boxSegOK I mdl 9 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r09_09_2 : boxSegOK I mdl 9 9 10
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 8, true), (12, Kind.TU, 5, false), (12, Kind.TU, 1, false)] = true := by
  decide +kernel

theorem r09_09_3 : boxSegOK I mdl 9 9 15
    [(25, Kind.TU, 8, false), (25, Kind.TU, 8, false), (25, Kind.TU, 7, false), (25, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col09 : ∀ ib, ib ≤ 9 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 9 ib ic →
    BoxPasses I mdl 9 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r09_00_0) (boxSeg_sound r09_00_1) (boxSeg_sound r09_00_2) (boxSeg_sound r09_00_3), boxRow_of_segs (boxSeg_sound r09_01_0) (boxSeg_sound r09_01_1) (boxSeg_sound r09_01_2) (boxSeg_sound r09_01_3), boxRow_of_segs (boxSeg_sound r09_02_0) (boxSeg_sound r09_02_1) (boxSeg_sound r09_02_2) (boxSeg_sound r09_02_3), boxRow_of_segs (boxSeg_sound r09_03_0) (boxSeg_sound r09_03_1) (boxSeg_sound r09_03_2) (boxSeg_sound r09_03_3), boxRow_of_segs (boxSeg_sound r09_04_0) (boxSeg_sound r09_04_1) (boxSeg_sound r09_04_2) (boxSeg_sound r09_04_3), boxRow_of_segs (boxSeg_sound r09_05_0) (boxSeg_sound r09_05_1) (boxSeg_sound r09_05_2) (boxSeg_sound r09_05_3), boxRow_of_segs (boxSeg_sound r09_06_0) (boxSeg_sound r09_06_1) (boxSeg_sound r09_06_2) (boxSeg_sound r09_06_3), boxRow_of_segs (boxSeg_sound r09_07_0) (boxSeg_sound r09_07_1) (boxSeg_sound r09_07_2) (boxSeg_sound r09_07_3), boxRow_of_segs (boxSeg_sound r09_08_0) (boxSeg_sound r09_08_1) (boxSeg_sound r09_08_2) (boxSeg_sound r09_08_3), boxRow_of_segs (boxSeg_sound r09_09_0) (boxSeg_sound r09_09_1) (boxSeg_sound r09_09_2) (boxSeg_sound r09_09_3)]

end Erdos883.MidCerts.I04801
