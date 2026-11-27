import Erdos883.MidCerts.I50000A18P1

/-! Box rows `ib ∈ [16, 18]` of column `ia = 18` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r18_16_0 : boxSegOK I mdl 18 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_16_1 : boxSegOK I mdl 18 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_16_2 : boxSegOK I mdl 18 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_16_3 : boxSegOK I mdl 18 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 10, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_17_0 : boxSegOK I mdl 18 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_17_1 : boxSegOK I mdl 18 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_17_2 : boxSegOK I mdl 18 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_17_3 : boxSegOK I mdl 18 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r18_18_0 : boxSegOK I mdl 18 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_18_1 : boxSegOK I mdl 18 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_18_2 : boxSegOK I mdl 18 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_18_3 : boxSegOK I mdl 18 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col18 : ∀ ib, ib ≤ 18 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 18 ib ic →
    BoxPasses I mdl 18 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r18_00_0) (boxSeg_sound r18_00_1) (boxSeg_sound r18_00_2) (boxSeg_sound r18_00_3), boxRow_of_segs (boxSeg_sound r18_01_0) (boxSeg_sound r18_01_1) (boxSeg_sound r18_01_2) (boxSeg_sound r18_01_3), boxRow_of_segs (boxSeg_sound r18_02_0) (boxSeg_sound r18_02_1) (boxSeg_sound r18_02_2) (boxSeg_sound r18_02_3), boxRow_of_segs (boxSeg_sound r18_03_0) (boxSeg_sound r18_03_1) (boxSeg_sound r18_03_2) (boxSeg_sound r18_03_3), boxRow_of_segs (boxSeg_sound r18_04_0) (boxSeg_sound r18_04_1) (boxSeg_sound r18_04_2) (boxSeg_sound r18_04_3), boxRow_of_segs (boxSeg_sound r18_05_0) (boxSeg_sound r18_05_1) (boxSeg_sound r18_05_2) (boxSeg_sound r18_05_3), boxRow_of_segs (boxSeg_sound r18_06_0) (boxSeg_sound r18_06_1) (boxSeg_sound r18_06_2) (boxSeg_sound r18_06_3), boxRow_of_segs (boxSeg_sound r18_07_0) (boxSeg_sound r18_07_1) (boxSeg_sound r18_07_2) (boxSeg_sound r18_07_3), boxRow_of_segs (boxSeg_sound r18_08_0) (boxSeg_sound r18_08_1) (boxSeg_sound r18_08_2) (boxSeg_sound r18_08_3), boxRow_of_segs (boxSeg_sound r18_09_0) (boxSeg_sound r18_09_1) (boxSeg_sound r18_09_2) (boxSeg_sound r18_09_3), boxRow_of_segs (boxSeg_sound r18_10_0) (boxSeg_sound r18_10_1) (boxSeg_sound r18_10_2) (boxSeg_sound r18_10_3), boxRow_of_segs (boxSeg_sound r18_11_0) (boxSeg_sound r18_11_1) (boxSeg_sound r18_11_2) (boxSeg_sound r18_11_3), boxRow_of_segs (boxSeg_sound r18_12_0) (boxSeg_sound r18_12_1) (boxSeg_sound r18_12_2) (boxSeg_sound r18_12_3), boxRow_of_segs (boxSeg_sound r18_13_0) (boxSeg_sound r18_13_1) (boxSeg_sound r18_13_2) (boxSeg_sound r18_13_3), boxRow_of_segs (boxSeg_sound r18_14_0) (boxSeg_sound r18_14_1) (boxSeg_sound r18_14_2) (boxSeg_sound r18_14_3), boxRow_of_segs (boxSeg_sound r18_15_0) (boxSeg_sound r18_15_1) (boxSeg_sound r18_15_2) (boxSeg_sound r18_15_3), boxRow_of_segs (boxSeg_sound r18_16_0) (boxSeg_sound r18_16_1) (boxSeg_sound r18_16_2) (boxSeg_sound r18_16_3), boxRow_of_segs (boxSeg_sound r18_17_0) (boxSeg_sound r18_17_1) (boxSeg_sound r18_17_2) (boxSeg_sound r18_17_3), boxRow_of_segs (boxSeg_sound r18_18_0) (boxSeg_sound r18_18_1) (boxSeg_sound r18_18_2) (boxSeg_sound r18_18_3)]

end Erdos883.MidCerts.I50000
