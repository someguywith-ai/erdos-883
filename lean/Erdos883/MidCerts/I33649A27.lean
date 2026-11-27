import Erdos883.MidCerts.I33649A27P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 27` on `[33649, 50000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r27_16_0 : boxSegOK I mdl 27 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_16_1 : boxSegOK I mdl 27 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_16_2 : boxSegOK I mdl 27 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_16_3 : boxSegOK I mdl 27 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_17_0 : boxSegOK I mdl 27 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_17_1 : boxSegOK I mdl 27 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_17_2 : boxSegOK I mdl 27 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_17_3 : boxSegOK I mdl 27 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_18_0 : boxSegOK I mdl 27 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_18_1 : boxSegOK I mdl 27 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_18_2 : boxSegOK I mdl 27 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_18_3 : boxSegOK I mdl 27 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r27_19_0 : boxSegOK I mdl 27 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r27_19_1 : boxSegOK I mdl 27 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r27_19_2 : boxSegOK I mdl 27 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r27_19_3 : boxSegOK I mdl 27 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col27 : ∀ ib, ib ≤ 27 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 27 ib ic →
    BoxPasses I mdl 27 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r27_00_0) (boxSeg_sound r27_00_1) (boxSeg_sound r27_00_2) (boxSeg_sound r27_00_3), boxRow_of_segs (boxSeg_sound r27_01_0) (boxSeg_sound r27_01_1) (boxSeg_sound r27_01_2) (boxSeg_sound r27_01_3), boxRow_of_segs (boxSeg_sound r27_02_0) (boxSeg_sound r27_02_1) (boxSeg_sound r27_02_2) (boxSeg_sound r27_02_3), boxRow_of_segs (boxSeg_sound r27_03_0) (boxSeg_sound r27_03_1) (boxSeg_sound r27_03_2) (boxSeg_sound r27_03_3), boxRow_of_segs (boxSeg_sound r27_04_0) (boxSeg_sound r27_04_1) (boxSeg_sound r27_04_2) (boxSeg_sound r27_04_3), boxRow_of_segs (boxSeg_sound r27_05_0) (boxSeg_sound r27_05_1) (boxSeg_sound r27_05_2) (boxSeg_sound r27_05_3), boxRow_of_segs (boxSeg_sound r27_06_0) (boxSeg_sound r27_06_1) (boxSeg_sound r27_06_2) (boxSeg_sound r27_06_3), boxRow_of_segs (boxSeg_sound r27_07_0) (boxSeg_sound r27_07_1) (boxSeg_sound r27_07_2) (boxSeg_sound r27_07_3), boxRow_of_segs (boxSeg_sound r27_08_0) (boxSeg_sound r27_08_1) (boxSeg_sound r27_08_2) (boxSeg_sound r27_08_3), boxRow_of_segs (boxSeg_sound r27_09_0) (boxSeg_sound r27_09_1) (boxSeg_sound r27_09_2) (boxSeg_sound r27_09_3), boxRow_of_segs (boxSeg_sound r27_10_0) (boxSeg_sound r27_10_1) (boxSeg_sound r27_10_2) (boxSeg_sound r27_10_3), boxRow_of_segs (boxSeg_sound r27_11_0) (boxSeg_sound r27_11_1) (boxSeg_sound r27_11_2) (boxSeg_sound r27_11_3), boxRow_of_segs (boxSeg_sound r27_12_0) (boxSeg_sound r27_12_1) (boxSeg_sound r27_12_2) (boxSeg_sound r27_12_3), boxRow_of_segs (boxSeg_sound r27_13_0) (boxSeg_sound r27_13_1) (boxSeg_sound r27_13_2) (boxSeg_sound r27_13_3), boxRow_of_segs (boxSeg_sound r27_14_0) (boxSeg_sound r27_14_1) (boxSeg_sound r27_14_2) (boxSeg_sound r27_14_3), boxRow_of_segs (boxSeg_sound r27_15_0) (boxSeg_sound r27_15_1) (boxSeg_sound r27_15_2) (boxSeg_sound r27_15_3), boxRow_of_segs (boxSeg_sound r27_16_0) (boxSeg_sound r27_16_1) (boxSeg_sound r27_16_2) (boxSeg_sound r27_16_3), boxRow_of_segs (boxSeg_sound r27_17_0) (boxSeg_sound r27_17_1) (boxSeg_sound r27_17_2) (boxSeg_sound r27_17_3), boxRow_of_segs (boxSeg_sound r27_18_0) (boxSeg_sound r27_18_1) (boxSeg_sound r27_18_2) (boxSeg_sound r27_18_3), boxRow_of_segs (boxSeg_sound r27_19_0) (boxSeg_sound r27_19_1) (boxSeg_sound r27_19_2) (boxSeg_sound r27_19_3)]

end Erdos883.MidCerts.I33649
