import Erdos883.MidCerts.I10000A31P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 31` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r31_16_0 : boxSegOK I mdl 31 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_16_1 : boxSegOK I mdl 31 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_16_2 : boxSegOK I mdl 31 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_16_3 : boxSegOK I mdl 31 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_17_0 : boxSegOK I mdl 31 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_17_1 : boxSegOK I mdl 31 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_17_2 : boxSegOK I mdl 31 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_17_3 : boxSegOK I mdl 31 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_18_0 : boxSegOK I mdl 31 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_18_1 : boxSegOK I mdl 31 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_18_2 : boxSegOK I mdl 31 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_18_3 : boxSegOK I mdl 31 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r31_19_0 : boxSegOK I mdl 31 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r31_19_1 : boxSegOK I mdl 31 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r31_19_2 : boxSegOK I mdl 31 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r31_19_3 : boxSegOK I mdl 31 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col31 : ∀ ib, ib ≤ 31 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 31 ib ic →
    BoxPasses I mdl 31 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r31_00_0) (boxSeg_sound r31_00_1) (boxSeg_sound r31_00_2) (boxSeg_sound r31_00_3), boxRow_of_segs (boxSeg_sound r31_01_0) (boxSeg_sound r31_01_1) (boxSeg_sound r31_01_2) (boxSeg_sound r31_01_3), boxRow_of_segs (boxSeg_sound r31_02_0) (boxSeg_sound r31_02_1) (boxSeg_sound r31_02_2) (boxSeg_sound r31_02_3), boxRow_of_segs (boxSeg_sound r31_03_0) (boxSeg_sound r31_03_1) (boxSeg_sound r31_03_2) (boxSeg_sound r31_03_3), boxRow_of_segs (boxSeg_sound r31_04_0) (boxSeg_sound r31_04_1) (boxSeg_sound r31_04_2) (boxSeg_sound r31_04_3), boxRow_of_segs (boxSeg_sound r31_05_0) (boxSeg_sound r31_05_1) (boxSeg_sound r31_05_2) (boxSeg_sound r31_05_3), boxRow_of_segs (boxSeg_sound r31_06_0) (boxSeg_sound r31_06_1) (boxSeg_sound r31_06_2) (boxSeg_sound r31_06_3), boxRow_of_segs (boxSeg_sound r31_07_0) (boxSeg_sound r31_07_1) (boxSeg_sound r31_07_2) (boxSeg_sound r31_07_3), boxRow_of_segs (boxSeg_sound r31_08_0) (boxSeg_sound r31_08_1) (boxSeg_sound r31_08_2) (boxSeg_sound r31_08_3), boxRow_of_segs (boxSeg_sound r31_09_0) (boxSeg_sound r31_09_1) (boxSeg_sound r31_09_2) (boxSeg_sound r31_09_3), boxRow_of_segs (boxSeg_sound r31_10_0) (boxSeg_sound r31_10_1) (boxSeg_sound r31_10_2) (boxSeg_sound r31_10_3), boxRow_of_segs (boxSeg_sound r31_11_0) (boxSeg_sound r31_11_1) (boxSeg_sound r31_11_2) (boxSeg_sound r31_11_3), boxRow_of_segs (boxSeg_sound r31_12_0) (boxSeg_sound r31_12_1) (boxSeg_sound r31_12_2) (boxSeg_sound r31_12_3), boxRow_of_segs (boxSeg_sound r31_13_0) (boxSeg_sound r31_13_1) (boxSeg_sound r31_13_2) (boxSeg_sound r31_13_3), boxRow_of_segs (boxSeg_sound r31_14_0) (boxSeg_sound r31_14_1) (boxSeg_sound r31_14_2) (boxSeg_sound r31_14_3), boxRow_of_segs (boxSeg_sound r31_15_0) (boxSeg_sound r31_15_1) (boxSeg_sound r31_15_2) (boxSeg_sound r31_15_3), boxRow_of_segs (boxSeg_sound r31_16_0) (boxSeg_sound r31_16_1) (boxSeg_sound r31_16_2) (boxSeg_sound r31_16_3), boxRow_of_segs (boxSeg_sound r31_17_0) (boxSeg_sound r31_17_1) (boxSeg_sound r31_17_2) (boxSeg_sound r31_17_3), boxRow_of_segs (boxSeg_sound r31_18_0) (boxSeg_sound r31_18_1) (boxSeg_sound r31_18_2) (boxSeg_sound r31_18_3), boxRow_of_segs (boxSeg_sound r31_19_0) (boxSeg_sound r31_19_1) (boxSeg_sound r31_19_2) (boxSeg_sound r31_19_3)]

end Erdos883.MidCerts.I10000
