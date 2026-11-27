import Erdos883.MidCerts.I10000A28P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 28` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r28_16_0 : boxSegOK I mdl 28 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_16_1 : boxSegOK I mdl 28 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_16_2 : boxSegOK I mdl 28 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_16_3 : boxSegOK I mdl 28 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_17_0 : boxSegOK I mdl 28 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_17_1 : boxSegOK I mdl 28 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_17_2 : boxSegOK I mdl 28 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_17_3 : boxSegOK I mdl 28 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_18_0 : boxSegOK I mdl 28 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_18_1 : boxSegOK I mdl 28 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_18_2 : boxSegOK I mdl 28 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_18_3 : boxSegOK I mdl 28 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r28_19_0 : boxSegOK I mdl 28 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r28_19_1 : boxSegOK I mdl 28 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r28_19_2 : boxSegOK I mdl 28 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r28_19_3 : boxSegOK I mdl 28 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col28 : ∀ ib, ib ≤ 28 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 28 ib ic →
    BoxPasses I mdl 28 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r28_00_0) (boxSeg_sound r28_00_1) (boxSeg_sound r28_00_2) (boxSeg_sound r28_00_3), boxRow_of_segs (boxSeg_sound r28_01_0) (boxSeg_sound r28_01_1) (boxSeg_sound r28_01_2) (boxSeg_sound r28_01_3), boxRow_of_segs (boxSeg_sound r28_02_0) (boxSeg_sound r28_02_1) (boxSeg_sound r28_02_2) (boxSeg_sound r28_02_3), boxRow_of_segs (boxSeg_sound r28_03_0) (boxSeg_sound r28_03_1) (boxSeg_sound r28_03_2) (boxSeg_sound r28_03_3), boxRow_of_segs (boxSeg_sound r28_04_0) (boxSeg_sound r28_04_1) (boxSeg_sound r28_04_2) (boxSeg_sound r28_04_3), boxRow_of_segs (boxSeg_sound r28_05_0) (boxSeg_sound r28_05_1) (boxSeg_sound r28_05_2) (boxSeg_sound r28_05_3), boxRow_of_segs (boxSeg_sound r28_06_0) (boxSeg_sound r28_06_1) (boxSeg_sound r28_06_2) (boxSeg_sound r28_06_3), boxRow_of_segs (boxSeg_sound r28_07_0) (boxSeg_sound r28_07_1) (boxSeg_sound r28_07_2) (boxSeg_sound r28_07_3), boxRow_of_segs (boxSeg_sound r28_08_0) (boxSeg_sound r28_08_1) (boxSeg_sound r28_08_2) (boxSeg_sound r28_08_3), boxRow_of_segs (boxSeg_sound r28_09_0) (boxSeg_sound r28_09_1) (boxSeg_sound r28_09_2) (boxSeg_sound r28_09_3), boxRow_of_segs (boxSeg_sound r28_10_0) (boxSeg_sound r28_10_1) (boxSeg_sound r28_10_2) (boxSeg_sound r28_10_3), boxRow_of_segs (boxSeg_sound r28_11_0) (boxSeg_sound r28_11_1) (boxSeg_sound r28_11_2) (boxSeg_sound r28_11_3), boxRow_of_segs (boxSeg_sound r28_12_0) (boxSeg_sound r28_12_1) (boxSeg_sound r28_12_2) (boxSeg_sound r28_12_3), boxRow_of_segs (boxSeg_sound r28_13_0) (boxSeg_sound r28_13_1) (boxSeg_sound r28_13_2) (boxSeg_sound r28_13_3), boxRow_of_segs (boxSeg_sound r28_14_0) (boxSeg_sound r28_14_1) (boxSeg_sound r28_14_2) (boxSeg_sound r28_14_3), boxRow_of_segs (boxSeg_sound r28_15_0) (boxSeg_sound r28_15_1) (boxSeg_sound r28_15_2) (boxSeg_sound r28_15_3), boxRow_of_segs (boxSeg_sound r28_16_0) (boxSeg_sound r28_16_1) (boxSeg_sound r28_16_2) (boxSeg_sound r28_16_3), boxRow_of_segs (boxSeg_sound r28_17_0) (boxSeg_sound r28_17_1) (boxSeg_sound r28_17_2) (boxSeg_sound r28_17_3), boxRow_of_segs (boxSeg_sound r28_18_0) (boxSeg_sound r28_18_1) (boxSeg_sound r28_18_2) (boxSeg_sound r28_18_3), boxRow_of_segs (boxSeg_sound r28_19_0) (boxSeg_sound r28_19_1) (boxSeg_sound r28_19_2) (boxSeg_sound r28_19_3)]

end Erdos883.MidCerts.I10000
