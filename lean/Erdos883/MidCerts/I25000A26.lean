import Erdos883.MidCerts.I25000A26P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 26` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r26_16_0 : boxSegOK I mdl 26 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_16_1 : boxSegOK I mdl 26 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_16_2 : boxSegOK I mdl 26 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_16_3 : boxSegOK I mdl 26 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_17_0 : boxSegOK I mdl 26 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_17_1 : boxSegOK I mdl 26 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_17_2 : boxSegOK I mdl 26 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_17_3 : boxSegOK I mdl 26 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_18_0 : boxSegOK I mdl 26 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_18_1 : boxSegOK I mdl 26 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_18_2 : boxSegOK I mdl 26 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_18_3 : boxSegOK I mdl 26 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r26_19_0 : boxSegOK I mdl 26 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r26_19_1 : boxSegOK I mdl 26 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r26_19_2 : boxSegOK I mdl 26 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r26_19_3 : boxSegOK I mdl 26 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col26 : ∀ ib, ib ≤ 26 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 26 ib ic →
    BoxPasses I mdl 26 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r26_00_0) (boxSeg_sound r26_00_1) (boxSeg_sound r26_00_2) (boxSeg_sound r26_00_3), boxRow_of_segs (boxSeg_sound r26_01_0) (boxSeg_sound r26_01_1) (boxSeg_sound r26_01_2) (boxSeg_sound r26_01_3), boxRow_of_segs (boxSeg_sound r26_02_0) (boxSeg_sound r26_02_1) (boxSeg_sound r26_02_2) (boxSeg_sound r26_02_3), boxRow_of_segs (boxSeg_sound r26_03_0) (boxSeg_sound r26_03_1) (boxSeg_sound r26_03_2) (boxSeg_sound r26_03_3), boxRow_of_segs (boxSeg_sound r26_04_0) (boxSeg_sound r26_04_1) (boxSeg_sound r26_04_2) (boxSeg_sound r26_04_3), boxRow_of_segs (boxSeg_sound r26_05_0) (boxSeg_sound r26_05_1) (boxSeg_sound r26_05_2) (boxSeg_sound r26_05_3), boxRow_of_segs (boxSeg_sound r26_06_0) (boxSeg_sound r26_06_1) (boxSeg_sound r26_06_2) (boxSeg_sound r26_06_3), boxRow_of_segs (boxSeg_sound r26_07_0) (boxSeg_sound r26_07_1) (boxSeg_sound r26_07_2) (boxSeg_sound r26_07_3), boxRow_of_segs (boxSeg_sound r26_08_0) (boxSeg_sound r26_08_1) (boxSeg_sound r26_08_2) (boxSeg_sound r26_08_3), boxRow_of_segs (boxSeg_sound r26_09_0) (boxSeg_sound r26_09_1) (boxSeg_sound r26_09_2) (boxSeg_sound r26_09_3), boxRow_of_segs (boxSeg_sound r26_10_0) (boxSeg_sound r26_10_1) (boxSeg_sound r26_10_2) (boxSeg_sound r26_10_3), boxRow_of_segs (boxSeg_sound r26_11_0) (boxSeg_sound r26_11_1) (boxSeg_sound r26_11_2) (boxSeg_sound r26_11_3), boxRow_of_segs (boxSeg_sound r26_12_0) (boxSeg_sound r26_12_1) (boxSeg_sound r26_12_2) (boxSeg_sound r26_12_3), boxRow_of_segs (boxSeg_sound r26_13_0) (boxSeg_sound r26_13_1) (boxSeg_sound r26_13_2) (boxSeg_sound r26_13_3), boxRow_of_segs (boxSeg_sound r26_14_0) (boxSeg_sound r26_14_1) (boxSeg_sound r26_14_2) (boxSeg_sound r26_14_3), boxRow_of_segs (boxSeg_sound r26_15_0) (boxSeg_sound r26_15_1) (boxSeg_sound r26_15_2) (boxSeg_sound r26_15_3), boxRow_of_segs (boxSeg_sound r26_16_0) (boxSeg_sound r26_16_1) (boxSeg_sound r26_16_2) (boxSeg_sound r26_16_3), boxRow_of_segs (boxSeg_sound r26_17_0) (boxSeg_sound r26_17_1) (boxSeg_sound r26_17_2) (boxSeg_sound r26_17_3), boxRow_of_segs (boxSeg_sound r26_18_0) (boxSeg_sound r26_18_1) (boxSeg_sound r26_18_2) (boxSeg_sound r26_18_3), boxRow_of_segs (boxSeg_sound r26_19_0) (boxSeg_sound r26_19_1) (boxSeg_sound r26_19_2) (boxSeg_sound r26_19_3)]

end Erdos883.MidCerts.I25000
