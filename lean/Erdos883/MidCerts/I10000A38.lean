import Erdos883.MidCerts.I10000A38P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 38` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r38_16_0 : boxSegOK I mdl 38 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_16_1 : boxSegOK I mdl 38 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_16_2 : boxSegOK I mdl 38 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_16_3 : boxSegOK I mdl 38 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_17_0 : boxSegOK I mdl 38 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_17_1 : boxSegOK I mdl 38 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_17_2 : boxSegOK I mdl 38 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_17_3 : boxSegOK I mdl 38 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_18_0 : boxSegOK I mdl 38 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_18_1 : boxSegOK I mdl 38 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_18_2 : boxSegOK I mdl 38 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_18_3 : boxSegOK I mdl 38 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r38_19_0 : boxSegOK I mdl 38 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r38_19_1 : boxSegOK I mdl 38 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r38_19_2 : boxSegOK I mdl 38 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r38_19_3 : boxSegOK I mdl 38 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col38 : ∀ ib, ib ≤ 38 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 38 ib ic →
    BoxPasses I mdl 38 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r38_00_0) (boxSeg_sound r38_00_1) (boxSeg_sound r38_00_2) (boxSeg_sound r38_00_3), boxRow_of_segs (boxSeg_sound r38_01_0) (boxSeg_sound r38_01_1) (boxSeg_sound r38_01_2) (boxSeg_sound r38_01_3), boxRow_of_segs (boxSeg_sound r38_02_0) (boxSeg_sound r38_02_1) (boxSeg_sound r38_02_2) (boxSeg_sound r38_02_3), boxRow_of_segs (boxSeg_sound r38_03_0) (boxSeg_sound r38_03_1) (boxSeg_sound r38_03_2) (boxSeg_sound r38_03_3), boxRow_of_segs (boxSeg_sound r38_04_0) (boxSeg_sound r38_04_1) (boxSeg_sound r38_04_2) (boxSeg_sound r38_04_3), boxRow_of_segs (boxSeg_sound r38_05_0) (boxSeg_sound r38_05_1) (boxSeg_sound r38_05_2) (boxSeg_sound r38_05_3), boxRow_of_segs (boxSeg_sound r38_06_0) (boxSeg_sound r38_06_1) (boxSeg_sound r38_06_2) (boxSeg_sound r38_06_3), boxRow_of_segs (boxSeg_sound r38_07_0) (boxSeg_sound r38_07_1) (boxSeg_sound r38_07_2) (boxSeg_sound r38_07_3), boxRow_of_segs (boxSeg_sound r38_08_0) (boxSeg_sound r38_08_1) (boxSeg_sound r38_08_2) (boxSeg_sound r38_08_3), boxRow_of_segs (boxSeg_sound r38_09_0) (boxSeg_sound r38_09_1) (boxSeg_sound r38_09_2) (boxSeg_sound r38_09_3), boxRow_of_segs (boxSeg_sound r38_10_0) (boxSeg_sound r38_10_1) (boxSeg_sound r38_10_2) (boxSeg_sound r38_10_3), boxRow_of_segs (boxSeg_sound r38_11_0) (boxSeg_sound r38_11_1) (boxSeg_sound r38_11_2) (boxSeg_sound r38_11_3), boxRow_of_segs (boxSeg_sound r38_12_0) (boxSeg_sound r38_12_1) (boxSeg_sound r38_12_2) (boxSeg_sound r38_12_3), boxRow_of_segs (boxSeg_sound r38_13_0) (boxSeg_sound r38_13_1) (boxSeg_sound r38_13_2) (boxSeg_sound r38_13_3), boxRow_of_segs (boxSeg_sound r38_14_0) (boxSeg_sound r38_14_1) (boxSeg_sound r38_14_2) (boxSeg_sound r38_14_3), boxRow_of_segs (boxSeg_sound r38_15_0) (boxSeg_sound r38_15_1) (boxSeg_sound r38_15_2) (boxSeg_sound r38_15_3), boxRow_of_segs (boxSeg_sound r38_16_0) (boxSeg_sound r38_16_1) (boxSeg_sound r38_16_2) (boxSeg_sound r38_16_3), boxRow_of_segs (boxSeg_sound r38_17_0) (boxSeg_sound r38_17_1) (boxSeg_sound r38_17_2) (boxSeg_sound r38_17_3), boxRow_of_segs (boxSeg_sound r38_18_0) (boxSeg_sound r38_18_1) (boxSeg_sound r38_18_2) (boxSeg_sound r38_18_3), boxRow_of_segs (boxSeg_sound r38_19_0) (boxSeg_sound r38_19_1) (boxSeg_sound r38_19_2) (boxSeg_sound r38_19_3)]

end Erdos883.MidCerts.I10000
