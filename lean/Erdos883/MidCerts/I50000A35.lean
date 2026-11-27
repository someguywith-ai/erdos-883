import Erdos883.MidCerts.I50000A35P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 35` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r35_16_0 : boxSegOK I mdl 35 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_16_1 : boxSegOK I mdl 35 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_16_2 : boxSegOK I mdl 35 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_16_3 : boxSegOK I mdl 35 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_17_0 : boxSegOK I mdl 35 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_17_1 : boxSegOK I mdl 35 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_17_2 : boxSegOK I mdl 35 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_17_3 : boxSegOK I mdl 35 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_18_0 : boxSegOK I mdl 35 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_18_1 : boxSegOK I mdl 35 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_18_2 : boxSegOK I mdl 35 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_18_3 : boxSegOK I mdl 35 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r35_19_0 : boxSegOK I mdl 35 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r35_19_1 : boxSegOK I mdl 35 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r35_19_2 : boxSegOK I mdl 35 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r35_19_3 : boxSegOK I mdl 35 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col35 : ∀ ib, ib ≤ 35 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 35 ib ic →
    BoxPasses I mdl 35 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r35_00_0) (boxSeg_sound r35_00_1) (boxSeg_sound r35_00_2) (boxSeg_sound r35_00_3), boxRow_of_segs (boxSeg_sound r35_01_0) (boxSeg_sound r35_01_1) (boxSeg_sound r35_01_2) (boxSeg_sound r35_01_3), boxRow_of_segs (boxSeg_sound r35_02_0) (boxSeg_sound r35_02_1) (boxSeg_sound r35_02_2) (boxSeg_sound r35_02_3), boxRow_of_segs (boxSeg_sound r35_03_0) (boxSeg_sound r35_03_1) (boxSeg_sound r35_03_2) (boxSeg_sound r35_03_3), boxRow_of_segs (boxSeg_sound r35_04_0) (boxSeg_sound r35_04_1) (boxSeg_sound r35_04_2) (boxSeg_sound r35_04_3), boxRow_of_segs (boxSeg_sound r35_05_0) (boxSeg_sound r35_05_1) (boxSeg_sound r35_05_2) (boxSeg_sound r35_05_3), boxRow_of_segs (boxSeg_sound r35_06_0) (boxSeg_sound r35_06_1) (boxSeg_sound r35_06_2) (boxSeg_sound r35_06_3), boxRow_of_segs (boxSeg_sound r35_07_0) (boxSeg_sound r35_07_1) (boxSeg_sound r35_07_2) (boxSeg_sound r35_07_3), boxRow_of_segs (boxSeg_sound r35_08_0) (boxSeg_sound r35_08_1) (boxSeg_sound r35_08_2) (boxSeg_sound r35_08_3), boxRow_of_segs (boxSeg_sound r35_09_0) (boxSeg_sound r35_09_1) (boxSeg_sound r35_09_2) (boxSeg_sound r35_09_3), boxRow_of_segs (boxSeg_sound r35_10_0) (boxSeg_sound r35_10_1) (boxSeg_sound r35_10_2) (boxSeg_sound r35_10_3), boxRow_of_segs (boxSeg_sound r35_11_0) (boxSeg_sound r35_11_1) (boxSeg_sound r35_11_2) (boxSeg_sound r35_11_3), boxRow_of_segs (boxSeg_sound r35_12_0) (boxSeg_sound r35_12_1) (boxSeg_sound r35_12_2) (boxSeg_sound r35_12_3), boxRow_of_segs (boxSeg_sound r35_13_0) (boxSeg_sound r35_13_1) (boxSeg_sound r35_13_2) (boxSeg_sound r35_13_3), boxRow_of_segs (boxSeg_sound r35_14_0) (boxSeg_sound r35_14_1) (boxSeg_sound r35_14_2) (boxSeg_sound r35_14_3), boxRow_of_segs (boxSeg_sound r35_15_0) (boxSeg_sound r35_15_1) (boxSeg_sound r35_15_2) (boxSeg_sound r35_15_3), boxRow_of_segs (boxSeg_sound r35_16_0) (boxSeg_sound r35_16_1) (boxSeg_sound r35_16_2) (boxSeg_sound r35_16_3), boxRow_of_segs (boxSeg_sound r35_17_0) (boxSeg_sound r35_17_1) (boxSeg_sound r35_17_2) (boxSeg_sound r35_17_3), boxRow_of_segs (boxSeg_sound r35_18_0) (boxSeg_sound r35_18_1) (boxSeg_sound r35_18_2) (boxSeg_sound r35_18_3), boxRow_of_segs (boxSeg_sound r35_19_0) (boxSeg_sound r35_19_1) (boxSeg_sound r35_19_2) (boxSeg_sound r35_19_3)]

end Erdos883.MidCerts.I50000
