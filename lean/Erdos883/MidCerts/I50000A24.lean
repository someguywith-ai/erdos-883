import Erdos883.MidCerts.I50000A24P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 24` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r24_16_0 : boxSegOK I mdl 24 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_16_1 : boxSegOK I mdl 24 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_16_2 : boxSegOK I mdl 24 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_16_3 : boxSegOK I mdl 24 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_17_0 : boxSegOK I mdl 24 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_17_1 : boxSegOK I mdl 24 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_17_2 : boxSegOK I mdl 24 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_17_3 : boxSegOK I mdl 24 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_18_0 : boxSegOK I mdl 24 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_18_1 : boxSegOK I mdl 24 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_18_2 : boxSegOK I mdl 24 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_18_3 : boxSegOK I mdl 24 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r24_19_0 : boxSegOK I mdl 24 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r24_19_1 : boxSegOK I mdl 24 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r24_19_2 : boxSegOK I mdl 24 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r24_19_3 : boxSegOK I mdl 24 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col24 : ∀ ib, ib ≤ 24 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 24 ib ic →
    BoxPasses I mdl 24 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r24_00_0) (boxSeg_sound r24_00_1) (boxSeg_sound r24_00_2) (boxSeg_sound r24_00_3), boxRow_of_segs (boxSeg_sound r24_01_0) (boxSeg_sound r24_01_1) (boxSeg_sound r24_01_2) (boxSeg_sound r24_01_3), boxRow_of_segs (boxSeg_sound r24_02_0) (boxSeg_sound r24_02_1) (boxSeg_sound r24_02_2) (boxSeg_sound r24_02_3), boxRow_of_segs (boxSeg_sound r24_03_0) (boxSeg_sound r24_03_1) (boxSeg_sound r24_03_2) (boxSeg_sound r24_03_3), boxRow_of_segs (boxSeg_sound r24_04_0) (boxSeg_sound r24_04_1) (boxSeg_sound r24_04_2) (boxSeg_sound r24_04_3), boxRow_of_segs (boxSeg_sound r24_05_0) (boxSeg_sound r24_05_1) (boxSeg_sound r24_05_2) (boxSeg_sound r24_05_3), boxRow_of_segs (boxSeg_sound r24_06_0) (boxSeg_sound r24_06_1) (boxSeg_sound r24_06_2) (boxSeg_sound r24_06_3), boxRow_of_segs (boxSeg_sound r24_07_0) (boxSeg_sound r24_07_1) (boxSeg_sound r24_07_2) (boxSeg_sound r24_07_3), boxRow_of_segs (boxSeg_sound r24_08_0) (boxSeg_sound r24_08_1) (boxSeg_sound r24_08_2) (boxSeg_sound r24_08_3), boxRow_of_segs (boxSeg_sound r24_09_0) (boxSeg_sound r24_09_1) (boxSeg_sound r24_09_2) (boxSeg_sound r24_09_3), boxRow_of_segs (boxSeg_sound r24_10_0) (boxSeg_sound r24_10_1) (boxSeg_sound r24_10_2) (boxSeg_sound r24_10_3), boxRow_of_segs (boxSeg_sound r24_11_0) (boxSeg_sound r24_11_1) (boxSeg_sound r24_11_2) (boxSeg_sound r24_11_3), boxRow_of_segs (boxSeg_sound r24_12_0) (boxSeg_sound r24_12_1) (boxSeg_sound r24_12_2) (boxSeg_sound r24_12_3), boxRow_of_segs (boxSeg_sound r24_13_0) (boxSeg_sound r24_13_1) (boxSeg_sound r24_13_2) (boxSeg_sound r24_13_3), boxRow_of_segs (boxSeg_sound r24_14_0) (boxSeg_sound r24_14_1) (boxSeg_sound r24_14_2) (boxSeg_sound r24_14_3), boxRow_of_segs (boxSeg_sound r24_15_0) (boxSeg_sound r24_15_1) (boxSeg_sound r24_15_2) (boxSeg_sound r24_15_3), boxRow_of_segs (boxSeg_sound r24_16_0) (boxSeg_sound r24_16_1) (boxSeg_sound r24_16_2) (boxSeg_sound r24_16_3), boxRow_of_segs (boxSeg_sound r24_17_0) (boxSeg_sound r24_17_1) (boxSeg_sound r24_17_2) (boxSeg_sound r24_17_3), boxRow_of_segs (boxSeg_sound r24_18_0) (boxSeg_sound r24_18_1) (boxSeg_sound r24_18_2) (boxSeg_sound r24_18_3), boxRow_of_segs (boxSeg_sound r24_19_0) (boxSeg_sound r24_19_1) (boxSeg_sound r24_19_2) (boxSeg_sound r24_19_3)]

end Erdos883.MidCerts.I50000
