import Erdos883.MidCerts.I10000A23P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 23` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r23_16_0 : boxSegOK I mdl 23 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_16_1 : boxSegOK I mdl 23 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_16_2 : boxSegOK I mdl 23 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_16_3 : boxSegOK I mdl 23 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_17_0 : boxSegOK I mdl 23 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_17_1 : boxSegOK I mdl 23 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_17_2 : boxSegOK I mdl 23 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_17_3 : boxSegOK I mdl 23 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_18_0 : boxSegOK I mdl 23 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_18_1 : boxSegOK I mdl 23 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_18_2 : boxSegOK I mdl 23 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_18_3 : boxSegOK I mdl 23 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r23_19_0 : boxSegOK I mdl 23 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r23_19_1 : boxSegOK I mdl 23 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r23_19_2 : boxSegOK I mdl 23 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r23_19_3 : boxSegOK I mdl 23 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col23 : ∀ ib, ib ≤ 23 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 23 ib ic →
    BoxPasses I mdl 23 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r23_00_0) (boxSeg_sound r23_00_1) (boxSeg_sound r23_00_2) (boxSeg_sound r23_00_3), boxRow_of_segs (boxSeg_sound r23_01_0) (boxSeg_sound r23_01_1) (boxSeg_sound r23_01_2) (boxSeg_sound r23_01_3), boxRow_of_segs (boxSeg_sound r23_02_0) (boxSeg_sound r23_02_1) (boxSeg_sound r23_02_2) (boxSeg_sound r23_02_3), boxRow_of_segs (boxSeg_sound r23_03_0) (boxSeg_sound r23_03_1) (boxSeg_sound r23_03_2) (boxSeg_sound r23_03_3), boxRow_of_segs (boxSeg_sound r23_04_0) (boxSeg_sound r23_04_1) (boxSeg_sound r23_04_2) (boxSeg_sound r23_04_3), boxRow_of_segs (boxSeg_sound r23_05_0) (boxSeg_sound r23_05_1) (boxSeg_sound r23_05_2) (boxSeg_sound r23_05_3), boxRow_of_segs (boxSeg_sound r23_06_0) (boxSeg_sound r23_06_1) (boxSeg_sound r23_06_2) (boxSeg_sound r23_06_3), boxRow_of_segs (boxSeg_sound r23_07_0) (boxSeg_sound r23_07_1) (boxSeg_sound r23_07_2) (boxSeg_sound r23_07_3), boxRow_of_segs (boxSeg_sound r23_08_0) (boxSeg_sound r23_08_1) (boxSeg_sound r23_08_2) (boxSeg_sound r23_08_3), boxRow_of_segs (boxSeg_sound r23_09_0) (boxSeg_sound r23_09_1) (boxSeg_sound r23_09_2) (boxSeg_sound r23_09_3), boxRow_of_segs (boxSeg_sound r23_10_0) (boxSeg_sound r23_10_1) (boxSeg_sound r23_10_2) (boxSeg_sound r23_10_3), boxRow_of_segs (boxSeg_sound r23_11_0) (boxSeg_sound r23_11_1) (boxSeg_sound r23_11_2) (boxSeg_sound r23_11_3), boxRow_of_segs (boxSeg_sound r23_12_0) (boxSeg_sound r23_12_1) (boxSeg_sound r23_12_2) (boxSeg_sound r23_12_3), boxRow_of_segs (boxSeg_sound r23_13_0) (boxSeg_sound r23_13_1) (boxSeg_sound r23_13_2) (boxSeg_sound r23_13_3), boxRow_of_segs (boxSeg_sound r23_14_0) (boxSeg_sound r23_14_1) (boxSeg_sound r23_14_2) (boxSeg_sound r23_14_3), boxRow_of_segs (boxSeg_sound r23_15_0) (boxSeg_sound r23_15_1) (boxSeg_sound r23_15_2) (boxSeg_sound r23_15_3), boxRow_of_segs (boxSeg_sound r23_16_0) (boxSeg_sound r23_16_1) (boxSeg_sound r23_16_2) (boxSeg_sound r23_16_3), boxRow_of_segs (boxSeg_sound r23_17_0) (boxSeg_sound r23_17_1) (boxSeg_sound r23_17_2) (boxSeg_sound r23_17_3), boxRow_of_segs (boxSeg_sound r23_18_0) (boxSeg_sound r23_18_1) (boxSeg_sound r23_18_2) (boxSeg_sound r23_18_3), boxRow_of_segs (boxSeg_sound r23_19_0) (boxSeg_sound r23_19_1) (boxSeg_sound r23_19_2) (boxSeg_sound r23_19_3)]

end Erdos883.MidCerts.I10000
