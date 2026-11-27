import Erdos883.MidCerts.I33649A29P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 29` on `[33649, 50000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r29_16_0 : boxSegOK I mdl 29 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_16_1 : boxSegOK I mdl 29 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_16_2 : boxSegOK I mdl 29 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_16_3 : boxSegOK I mdl 29 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_17_0 : boxSegOK I mdl 29 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_17_1 : boxSegOK I mdl 29 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_17_2 : boxSegOK I mdl 29 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_17_3 : boxSegOK I mdl 29 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_18_0 : boxSegOK I mdl 29 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_18_1 : boxSegOK I mdl 29 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_18_2 : boxSegOK I mdl 29 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_18_3 : boxSegOK I mdl 29 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r29_19_0 : boxSegOK I mdl 29 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r29_19_1 : boxSegOK I mdl 29 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r29_19_2 : boxSegOK I mdl 29 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r29_19_3 : boxSegOK I mdl 29 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col29 : ∀ ib, ib ≤ 29 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 29 ib ic →
    BoxPasses I mdl 29 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r29_00_0) (boxSeg_sound r29_00_1) (boxSeg_sound r29_00_2) (boxSeg_sound r29_00_3), boxRow_of_segs (boxSeg_sound r29_01_0) (boxSeg_sound r29_01_1) (boxSeg_sound r29_01_2) (boxSeg_sound r29_01_3), boxRow_of_segs (boxSeg_sound r29_02_0) (boxSeg_sound r29_02_1) (boxSeg_sound r29_02_2) (boxSeg_sound r29_02_3), boxRow_of_segs (boxSeg_sound r29_03_0) (boxSeg_sound r29_03_1) (boxSeg_sound r29_03_2) (boxSeg_sound r29_03_3), boxRow_of_segs (boxSeg_sound r29_04_0) (boxSeg_sound r29_04_1) (boxSeg_sound r29_04_2) (boxSeg_sound r29_04_3), boxRow_of_segs (boxSeg_sound r29_05_0) (boxSeg_sound r29_05_1) (boxSeg_sound r29_05_2) (boxSeg_sound r29_05_3), boxRow_of_segs (boxSeg_sound r29_06_0) (boxSeg_sound r29_06_1) (boxSeg_sound r29_06_2) (boxSeg_sound r29_06_3), boxRow_of_segs (boxSeg_sound r29_07_0) (boxSeg_sound r29_07_1) (boxSeg_sound r29_07_2) (boxSeg_sound r29_07_3), boxRow_of_segs (boxSeg_sound r29_08_0) (boxSeg_sound r29_08_1) (boxSeg_sound r29_08_2) (boxSeg_sound r29_08_3), boxRow_of_segs (boxSeg_sound r29_09_0) (boxSeg_sound r29_09_1) (boxSeg_sound r29_09_2) (boxSeg_sound r29_09_3), boxRow_of_segs (boxSeg_sound r29_10_0) (boxSeg_sound r29_10_1) (boxSeg_sound r29_10_2) (boxSeg_sound r29_10_3), boxRow_of_segs (boxSeg_sound r29_11_0) (boxSeg_sound r29_11_1) (boxSeg_sound r29_11_2) (boxSeg_sound r29_11_3), boxRow_of_segs (boxSeg_sound r29_12_0) (boxSeg_sound r29_12_1) (boxSeg_sound r29_12_2) (boxSeg_sound r29_12_3), boxRow_of_segs (boxSeg_sound r29_13_0) (boxSeg_sound r29_13_1) (boxSeg_sound r29_13_2) (boxSeg_sound r29_13_3), boxRow_of_segs (boxSeg_sound r29_14_0) (boxSeg_sound r29_14_1) (boxSeg_sound r29_14_2) (boxSeg_sound r29_14_3), boxRow_of_segs (boxSeg_sound r29_15_0) (boxSeg_sound r29_15_1) (boxSeg_sound r29_15_2) (boxSeg_sound r29_15_3), boxRow_of_segs (boxSeg_sound r29_16_0) (boxSeg_sound r29_16_1) (boxSeg_sound r29_16_2) (boxSeg_sound r29_16_3), boxRow_of_segs (boxSeg_sound r29_17_0) (boxSeg_sound r29_17_1) (boxSeg_sound r29_17_2) (boxSeg_sound r29_17_3), boxRow_of_segs (boxSeg_sound r29_18_0) (boxSeg_sound r29_18_1) (boxSeg_sound r29_18_2) (boxSeg_sound r29_18_3), boxRow_of_segs (boxSeg_sound r29_19_0) (boxSeg_sound r29_19_1) (boxSeg_sound r29_19_2) (boxSeg_sound r29_19_3)]

end Erdos883.MidCerts.I33649
