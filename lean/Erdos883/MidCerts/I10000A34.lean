import Erdos883.MidCerts.I10000A34P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 34` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r34_16_0 : boxSegOK I mdl 34 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_16_1 : boxSegOK I mdl 34 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_16_2 : boxSegOK I mdl 34 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_16_3 : boxSegOK I mdl 34 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_17_0 : boxSegOK I mdl 34 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_17_1 : boxSegOK I mdl 34 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_17_2 : boxSegOK I mdl 34 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_17_3 : boxSegOK I mdl 34 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_18_0 : boxSegOK I mdl 34 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_18_1 : boxSegOK I mdl 34 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_18_2 : boxSegOK I mdl 34 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_18_3 : boxSegOK I mdl 34 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r34_19_0 : boxSegOK I mdl 34 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r34_19_1 : boxSegOK I mdl 34 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r34_19_2 : boxSegOK I mdl 34 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r34_19_3 : boxSegOK I mdl 34 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col34 : ∀ ib, ib ≤ 34 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 34 ib ic →
    BoxPasses I mdl 34 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r34_00_0) (boxSeg_sound r34_00_1) (boxSeg_sound r34_00_2) (boxSeg_sound r34_00_3), boxRow_of_segs (boxSeg_sound r34_01_0) (boxSeg_sound r34_01_1) (boxSeg_sound r34_01_2) (boxSeg_sound r34_01_3), boxRow_of_segs (boxSeg_sound r34_02_0) (boxSeg_sound r34_02_1) (boxSeg_sound r34_02_2) (boxSeg_sound r34_02_3), boxRow_of_segs (boxSeg_sound r34_03_0) (boxSeg_sound r34_03_1) (boxSeg_sound r34_03_2) (boxSeg_sound r34_03_3), boxRow_of_segs (boxSeg_sound r34_04_0) (boxSeg_sound r34_04_1) (boxSeg_sound r34_04_2) (boxSeg_sound r34_04_3), boxRow_of_segs (boxSeg_sound r34_05_0) (boxSeg_sound r34_05_1) (boxSeg_sound r34_05_2) (boxSeg_sound r34_05_3), boxRow_of_segs (boxSeg_sound r34_06_0) (boxSeg_sound r34_06_1) (boxSeg_sound r34_06_2) (boxSeg_sound r34_06_3), boxRow_of_segs (boxSeg_sound r34_07_0) (boxSeg_sound r34_07_1) (boxSeg_sound r34_07_2) (boxSeg_sound r34_07_3), boxRow_of_segs (boxSeg_sound r34_08_0) (boxSeg_sound r34_08_1) (boxSeg_sound r34_08_2) (boxSeg_sound r34_08_3), boxRow_of_segs (boxSeg_sound r34_09_0) (boxSeg_sound r34_09_1) (boxSeg_sound r34_09_2) (boxSeg_sound r34_09_3), boxRow_of_segs (boxSeg_sound r34_10_0) (boxSeg_sound r34_10_1) (boxSeg_sound r34_10_2) (boxSeg_sound r34_10_3), boxRow_of_segs (boxSeg_sound r34_11_0) (boxSeg_sound r34_11_1) (boxSeg_sound r34_11_2) (boxSeg_sound r34_11_3), boxRow_of_segs (boxSeg_sound r34_12_0) (boxSeg_sound r34_12_1) (boxSeg_sound r34_12_2) (boxSeg_sound r34_12_3), boxRow_of_segs (boxSeg_sound r34_13_0) (boxSeg_sound r34_13_1) (boxSeg_sound r34_13_2) (boxSeg_sound r34_13_3), boxRow_of_segs (boxSeg_sound r34_14_0) (boxSeg_sound r34_14_1) (boxSeg_sound r34_14_2) (boxSeg_sound r34_14_3), boxRow_of_segs (boxSeg_sound r34_15_0) (boxSeg_sound r34_15_1) (boxSeg_sound r34_15_2) (boxSeg_sound r34_15_3), boxRow_of_segs (boxSeg_sound r34_16_0) (boxSeg_sound r34_16_1) (boxSeg_sound r34_16_2) (boxSeg_sound r34_16_3), boxRow_of_segs (boxSeg_sound r34_17_0) (boxSeg_sound r34_17_1) (boxSeg_sound r34_17_2) (boxSeg_sound r34_17_3), boxRow_of_segs (boxSeg_sound r34_18_0) (boxSeg_sound r34_18_1) (boxSeg_sound r34_18_2) (boxSeg_sound r34_18_3), boxRow_of_segs (boxSeg_sound r34_19_0) (boxSeg_sound r34_19_1) (boxSeg_sound r34_19_2) (boxSeg_sound r34_19_3)]

end Erdos883.MidCerts.I10000
