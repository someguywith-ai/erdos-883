import Erdos883.MidCerts.I33649A11P0

/-! Box rows `ib ∈ [8, 11]` of column `ia = 11` on `[33649, 50000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r11_08_0 : boxSegOK I mdl 11 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_08_1 : boxSegOK I mdl 11 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_08_2 : boxSegOK I mdl 11 8 10
    [(12, Kind.UU, 12, false), (12, Kind.TU, 9, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r11_08_3 : boxSegOK I mdl 11 8 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r11_09_0 : boxSegOK I mdl 11 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_09_1 : boxSegOK I mdl 11 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_09_2 : boxSegOK I mdl 11 9 10
    [(12, Kind.UU, 12, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem r11_09_3 : boxSegOK I mdl 11 9 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 8, true), (12, Kind.TU, 8, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r11_10_0 : boxSegOK I mdl 11 10 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_10_1 : boxSegOK I mdl 11 10 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_10_2 : boxSegOK I mdl 11 10 10
    [(12, Kind.UU, 12, false), (12, Kind.TU, 9, false), (12, Kind.TU, 10, false), (12, Kind.TU, 9, true), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r11_10_3 : boxSegOK I mdl 11 10 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 11, false), (12, Kind.TU, 10, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r11_11_0 : boxSegOK I mdl 11 11 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_11_1 : boxSegOK I mdl 11 11 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_11_2 : boxSegOK I mdl 11 11 10
    [(12, Kind.UU, 12, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r11_11_3 : boxSegOK I mdl 11 11 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col11 : ∀ ib, ib ≤ 11 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 11 ib ic →
    BoxPasses I mdl 11 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r11_00_0) (boxSeg_sound r11_00_1) (boxSeg_sound r11_00_2) (boxSeg_sound r11_00_3), boxRow_of_segs (boxSeg_sound r11_01_0) (boxSeg_sound r11_01_1) (boxSeg_sound r11_01_2) (boxSeg_sound r11_01_3), boxRow_of_segs (boxSeg_sound r11_02_0) (boxSeg_sound r11_02_1) (boxSeg_sound r11_02_2) (boxSeg_sound r11_02_3), boxRow_of_segs (boxSeg_sound r11_03_0) (boxSeg_sound r11_03_1) (boxSeg_sound r11_03_2) (boxSeg_sound r11_03_3), boxRow_of_segs (boxSeg_sound r11_04_0) (boxSeg_sound r11_04_1) (boxSeg_sound r11_04_2) (boxSeg_sound r11_04_3), boxRow_of_segs (boxSeg_sound r11_05_0) (boxSeg_sound r11_05_1) (boxSeg_sound r11_05_2) (boxSeg_sound r11_05_3), boxRow_of_segs (boxSeg_sound r11_06_0) (boxSeg_sound r11_06_1) (boxSeg_sound r11_06_2) (boxSeg_sound r11_06_3), boxRow_of_segs (boxSeg_sound r11_07_0) (boxSeg_sound r11_07_1) (boxSeg_sound r11_07_2) (boxSeg_sound r11_07_3), boxRow_of_segs (boxSeg_sound r11_08_0) (boxSeg_sound r11_08_1) (boxSeg_sound r11_08_2) (boxSeg_sound r11_08_3), boxRow_of_segs (boxSeg_sound r11_09_0) (boxSeg_sound r11_09_1) (boxSeg_sound r11_09_2) (boxSeg_sound r11_09_3), boxRow_of_segs (boxSeg_sound r11_10_0) (boxSeg_sound r11_10_1) (boxSeg_sound r11_10_2) (boxSeg_sound r11_10_3), boxRow_of_segs (boxSeg_sound r11_11_0) (boxSeg_sound r11_11_1) (boxSeg_sound r11_11_2) (boxSeg_sound r11_11_3)]

end Erdos883.MidCerts.I33649
