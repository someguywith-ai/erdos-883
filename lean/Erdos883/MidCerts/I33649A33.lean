import Erdos883.MidCerts.I33649A33P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 33` on `[33649, 50000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r33_16_0 : boxSegOK I mdl 33 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_16_1 : boxSegOK I mdl 33 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_16_2 : boxSegOK I mdl 33 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_16_3 : boxSegOK I mdl 33 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_17_0 : boxSegOK I mdl 33 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_17_1 : boxSegOK I mdl 33 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_17_2 : boxSegOK I mdl 33 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_17_3 : boxSegOK I mdl 33 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_18_0 : boxSegOK I mdl 33 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_18_1 : boxSegOK I mdl 33 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_18_2 : boxSegOK I mdl 33 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_18_3 : boxSegOK I mdl 33 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r33_19_0 : boxSegOK I mdl 33 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r33_19_1 : boxSegOK I mdl 33 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r33_19_2 : boxSegOK I mdl 33 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r33_19_3 : boxSegOK I mdl 33 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col33 : ∀ ib, ib ≤ 33 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 33 ib ic →
    BoxPasses I mdl 33 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r33_00_0) (boxSeg_sound r33_00_1) (boxSeg_sound r33_00_2) (boxSeg_sound r33_00_3), boxRow_of_segs (boxSeg_sound r33_01_0) (boxSeg_sound r33_01_1) (boxSeg_sound r33_01_2) (boxSeg_sound r33_01_3), boxRow_of_segs (boxSeg_sound r33_02_0) (boxSeg_sound r33_02_1) (boxSeg_sound r33_02_2) (boxSeg_sound r33_02_3), boxRow_of_segs (boxSeg_sound r33_03_0) (boxSeg_sound r33_03_1) (boxSeg_sound r33_03_2) (boxSeg_sound r33_03_3), boxRow_of_segs (boxSeg_sound r33_04_0) (boxSeg_sound r33_04_1) (boxSeg_sound r33_04_2) (boxSeg_sound r33_04_3), boxRow_of_segs (boxSeg_sound r33_05_0) (boxSeg_sound r33_05_1) (boxSeg_sound r33_05_2) (boxSeg_sound r33_05_3), boxRow_of_segs (boxSeg_sound r33_06_0) (boxSeg_sound r33_06_1) (boxSeg_sound r33_06_2) (boxSeg_sound r33_06_3), boxRow_of_segs (boxSeg_sound r33_07_0) (boxSeg_sound r33_07_1) (boxSeg_sound r33_07_2) (boxSeg_sound r33_07_3), boxRow_of_segs (boxSeg_sound r33_08_0) (boxSeg_sound r33_08_1) (boxSeg_sound r33_08_2) (boxSeg_sound r33_08_3), boxRow_of_segs (boxSeg_sound r33_09_0) (boxSeg_sound r33_09_1) (boxSeg_sound r33_09_2) (boxSeg_sound r33_09_3), boxRow_of_segs (boxSeg_sound r33_10_0) (boxSeg_sound r33_10_1) (boxSeg_sound r33_10_2) (boxSeg_sound r33_10_3), boxRow_of_segs (boxSeg_sound r33_11_0) (boxSeg_sound r33_11_1) (boxSeg_sound r33_11_2) (boxSeg_sound r33_11_3), boxRow_of_segs (boxSeg_sound r33_12_0) (boxSeg_sound r33_12_1) (boxSeg_sound r33_12_2) (boxSeg_sound r33_12_3), boxRow_of_segs (boxSeg_sound r33_13_0) (boxSeg_sound r33_13_1) (boxSeg_sound r33_13_2) (boxSeg_sound r33_13_3), boxRow_of_segs (boxSeg_sound r33_14_0) (boxSeg_sound r33_14_1) (boxSeg_sound r33_14_2) (boxSeg_sound r33_14_3), boxRow_of_segs (boxSeg_sound r33_15_0) (boxSeg_sound r33_15_1) (boxSeg_sound r33_15_2) (boxSeg_sound r33_15_3), boxRow_of_segs (boxSeg_sound r33_16_0) (boxSeg_sound r33_16_1) (boxSeg_sound r33_16_2) (boxSeg_sound r33_16_3), boxRow_of_segs (boxSeg_sound r33_17_0) (boxSeg_sound r33_17_1) (boxSeg_sound r33_17_2) (boxSeg_sound r33_17_3), boxRow_of_segs (boxSeg_sound r33_18_0) (boxSeg_sound r33_18_1) (boxSeg_sound r33_18_2) (boxSeg_sound r33_18_3), boxRow_of_segs (boxSeg_sound r33_19_0) (boxSeg_sound r33_19_1) (boxSeg_sound r33_19_2) (boxSeg_sound r33_19_3)]

end Erdos883.MidCerts.I33649
