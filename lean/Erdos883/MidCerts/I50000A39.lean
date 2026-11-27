import Erdos883.MidCerts.I50000A39P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 39` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r39_16_0 : boxSegOK I mdl 39 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_16_1 : boxSegOK I mdl 39 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_16_2 : boxSegOK I mdl 39 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_16_3 : boxSegOK I mdl 39 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_17_0 : boxSegOK I mdl 39 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_17_1 : boxSegOK I mdl 39 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_17_2 : boxSegOK I mdl 39 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_17_3 : boxSegOK I mdl 39 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_18_0 : boxSegOK I mdl 39 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_18_1 : boxSegOK I mdl 39 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_18_2 : boxSegOK I mdl 39 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_18_3 : boxSegOK I mdl 39 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r39_19_0 : boxSegOK I mdl 39 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r39_19_1 : boxSegOK I mdl 39 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r39_19_2 : boxSegOK I mdl 39 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r39_19_3 : boxSegOK I mdl 39 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col39 : ∀ ib, ib ≤ 39 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 39 ib ic →
    BoxPasses I mdl 39 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r39_00_0) (boxSeg_sound r39_00_1) (boxSeg_sound r39_00_2) (boxSeg_sound r39_00_3), boxRow_of_segs (boxSeg_sound r39_01_0) (boxSeg_sound r39_01_1) (boxSeg_sound r39_01_2) (boxSeg_sound r39_01_3), boxRow_of_segs (boxSeg_sound r39_02_0) (boxSeg_sound r39_02_1) (boxSeg_sound r39_02_2) (boxSeg_sound r39_02_3), boxRow_of_segs (boxSeg_sound r39_03_0) (boxSeg_sound r39_03_1) (boxSeg_sound r39_03_2) (boxSeg_sound r39_03_3), boxRow_of_segs (boxSeg_sound r39_04_0) (boxSeg_sound r39_04_1) (boxSeg_sound r39_04_2) (boxSeg_sound r39_04_3), boxRow_of_segs (boxSeg_sound r39_05_0) (boxSeg_sound r39_05_1) (boxSeg_sound r39_05_2) (boxSeg_sound r39_05_3), boxRow_of_segs (boxSeg_sound r39_06_0) (boxSeg_sound r39_06_1) (boxSeg_sound r39_06_2) (boxSeg_sound r39_06_3), boxRow_of_segs (boxSeg_sound r39_07_0) (boxSeg_sound r39_07_1) (boxSeg_sound r39_07_2) (boxSeg_sound r39_07_3), boxRow_of_segs (boxSeg_sound r39_08_0) (boxSeg_sound r39_08_1) (boxSeg_sound r39_08_2) (boxSeg_sound r39_08_3), boxRow_of_segs (boxSeg_sound r39_09_0) (boxSeg_sound r39_09_1) (boxSeg_sound r39_09_2) (boxSeg_sound r39_09_3), boxRow_of_segs (boxSeg_sound r39_10_0) (boxSeg_sound r39_10_1) (boxSeg_sound r39_10_2) (boxSeg_sound r39_10_3), boxRow_of_segs (boxSeg_sound r39_11_0) (boxSeg_sound r39_11_1) (boxSeg_sound r39_11_2) (boxSeg_sound r39_11_3), boxRow_of_segs (boxSeg_sound r39_12_0) (boxSeg_sound r39_12_1) (boxSeg_sound r39_12_2) (boxSeg_sound r39_12_3), boxRow_of_segs (boxSeg_sound r39_13_0) (boxSeg_sound r39_13_1) (boxSeg_sound r39_13_2) (boxSeg_sound r39_13_3), boxRow_of_segs (boxSeg_sound r39_14_0) (boxSeg_sound r39_14_1) (boxSeg_sound r39_14_2) (boxSeg_sound r39_14_3), boxRow_of_segs (boxSeg_sound r39_15_0) (boxSeg_sound r39_15_1) (boxSeg_sound r39_15_2) (boxSeg_sound r39_15_3), boxRow_of_segs (boxSeg_sound r39_16_0) (boxSeg_sound r39_16_1) (boxSeg_sound r39_16_2) (boxSeg_sound r39_16_3), boxRow_of_segs (boxSeg_sound r39_17_0) (boxSeg_sound r39_17_1) (boxSeg_sound r39_17_2) (boxSeg_sound r39_17_3), boxRow_of_segs (boxSeg_sound r39_18_0) (boxSeg_sound r39_18_1) (boxSeg_sound r39_18_2) (boxSeg_sound r39_18_3), boxRow_of_segs (boxSeg_sound r39_19_0) (boxSeg_sound r39_19_1) (boxSeg_sound r39_19_2) (boxSeg_sound r39_19_3)]

end Erdos883.MidCerts.I50000
