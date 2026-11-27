import Erdos883.MidCerts.I25000A37P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 37` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r37_16_0 : boxSegOK I mdl 37 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_16_1 : boxSegOK I mdl 37 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_16_2 : boxSegOK I mdl 37 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_16_3 : boxSegOK I mdl 37 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_17_0 : boxSegOK I mdl 37 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_17_1 : boxSegOK I mdl 37 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_17_2 : boxSegOK I mdl 37 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_17_3 : boxSegOK I mdl 37 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_18_0 : boxSegOK I mdl 37 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_18_1 : boxSegOK I mdl 37 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_18_2 : boxSegOK I mdl 37 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_18_3 : boxSegOK I mdl 37 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r37_19_0 : boxSegOK I mdl 37 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r37_19_1 : boxSegOK I mdl 37 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r37_19_2 : boxSegOK I mdl 37 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r37_19_3 : boxSegOK I mdl 37 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col37 : ∀ ib, ib ≤ 37 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 37 ib ic →
    BoxPasses I mdl 37 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r37_00_0) (boxSeg_sound r37_00_1) (boxSeg_sound r37_00_2) (boxSeg_sound r37_00_3), boxRow_of_segs (boxSeg_sound r37_01_0) (boxSeg_sound r37_01_1) (boxSeg_sound r37_01_2) (boxSeg_sound r37_01_3), boxRow_of_segs (boxSeg_sound r37_02_0) (boxSeg_sound r37_02_1) (boxSeg_sound r37_02_2) (boxSeg_sound r37_02_3), boxRow_of_segs (boxSeg_sound r37_03_0) (boxSeg_sound r37_03_1) (boxSeg_sound r37_03_2) (boxSeg_sound r37_03_3), boxRow_of_segs (boxSeg_sound r37_04_0) (boxSeg_sound r37_04_1) (boxSeg_sound r37_04_2) (boxSeg_sound r37_04_3), boxRow_of_segs (boxSeg_sound r37_05_0) (boxSeg_sound r37_05_1) (boxSeg_sound r37_05_2) (boxSeg_sound r37_05_3), boxRow_of_segs (boxSeg_sound r37_06_0) (boxSeg_sound r37_06_1) (boxSeg_sound r37_06_2) (boxSeg_sound r37_06_3), boxRow_of_segs (boxSeg_sound r37_07_0) (boxSeg_sound r37_07_1) (boxSeg_sound r37_07_2) (boxSeg_sound r37_07_3), boxRow_of_segs (boxSeg_sound r37_08_0) (boxSeg_sound r37_08_1) (boxSeg_sound r37_08_2) (boxSeg_sound r37_08_3), boxRow_of_segs (boxSeg_sound r37_09_0) (boxSeg_sound r37_09_1) (boxSeg_sound r37_09_2) (boxSeg_sound r37_09_3), boxRow_of_segs (boxSeg_sound r37_10_0) (boxSeg_sound r37_10_1) (boxSeg_sound r37_10_2) (boxSeg_sound r37_10_3), boxRow_of_segs (boxSeg_sound r37_11_0) (boxSeg_sound r37_11_1) (boxSeg_sound r37_11_2) (boxSeg_sound r37_11_3), boxRow_of_segs (boxSeg_sound r37_12_0) (boxSeg_sound r37_12_1) (boxSeg_sound r37_12_2) (boxSeg_sound r37_12_3), boxRow_of_segs (boxSeg_sound r37_13_0) (boxSeg_sound r37_13_1) (boxSeg_sound r37_13_2) (boxSeg_sound r37_13_3), boxRow_of_segs (boxSeg_sound r37_14_0) (boxSeg_sound r37_14_1) (boxSeg_sound r37_14_2) (boxSeg_sound r37_14_3), boxRow_of_segs (boxSeg_sound r37_15_0) (boxSeg_sound r37_15_1) (boxSeg_sound r37_15_2) (boxSeg_sound r37_15_3), boxRow_of_segs (boxSeg_sound r37_16_0) (boxSeg_sound r37_16_1) (boxSeg_sound r37_16_2) (boxSeg_sound r37_16_3), boxRow_of_segs (boxSeg_sound r37_17_0) (boxSeg_sound r37_17_1) (boxSeg_sound r37_17_2) (boxSeg_sound r37_17_3), boxRow_of_segs (boxSeg_sound r37_18_0) (boxSeg_sound r37_18_1) (boxSeg_sound r37_18_2) (boxSeg_sound r37_18_3), boxRow_of_segs (boxSeg_sound r37_19_0) (boxSeg_sound r37_19_1) (boxSeg_sound r37_19_2) (boxSeg_sound r37_19_3)]

end Erdos883.MidCerts.I25000
