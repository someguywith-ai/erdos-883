import Erdos883.MidCerts.I33649A20P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 20` on `[33649, 50000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r20_16_0 : boxSegOK I mdl 20 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_16_1 : boxSegOK I mdl 20 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_16_2 : boxSegOK I mdl 20 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_16_3 : boxSegOK I mdl 20 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_17_0 : boxSegOK I mdl 20 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_17_1 : boxSegOK I mdl 20 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_17_2 : boxSegOK I mdl 20 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_17_3 : boxSegOK I mdl 20 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_18_0 : boxSegOK I mdl 20 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_18_1 : boxSegOK I mdl 20 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_18_2 : boxSegOK I mdl 20 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_18_3 : boxSegOK I mdl 20 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r20_19_0 : boxSegOK I mdl 20 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r20_19_1 : boxSegOK I mdl 20 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r20_19_2 : boxSegOK I mdl 20 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r20_19_3 : boxSegOK I mdl 20 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col20 : ∀ ib, ib ≤ 20 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 20 ib ic →
    BoxPasses I mdl 20 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r20_00_0) (boxSeg_sound r20_00_1) (boxSeg_sound r20_00_2) (boxSeg_sound r20_00_3), boxRow_of_segs (boxSeg_sound r20_01_0) (boxSeg_sound r20_01_1) (boxSeg_sound r20_01_2) (boxSeg_sound r20_01_3), boxRow_of_segs (boxSeg_sound r20_02_0) (boxSeg_sound r20_02_1) (boxSeg_sound r20_02_2) (boxSeg_sound r20_02_3), boxRow_of_segs (boxSeg_sound r20_03_0) (boxSeg_sound r20_03_1) (boxSeg_sound r20_03_2) (boxSeg_sound r20_03_3), boxRow_of_segs (boxSeg_sound r20_04_0) (boxSeg_sound r20_04_1) (boxSeg_sound r20_04_2) (boxSeg_sound r20_04_3), boxRow_of_segs (boxSeg_sound r20_05_0) (boxSeg_sound r20_05_1) (boxSeg_sound r20_05_2) (boxSeg_sound r20_05_3), boxRow_of_segs (boxSeg_sound r20_06_0) (boxSeg_sound r20_06_1) (boxSeg_sound r20_06_2) (boxSeg_sound r20_06_3), boxRow_of_segs (boxSeg_sound r20_07_0) (boxSeg_sound r20_07_1) (boxSeg_sound r20_07_2) (boxSeg_sound r20_07_3), boxRow_of_segs (boxSeg_sound r20_08_0) (boxSeg_sound r20_08_1) (boxSeg_sound r20_08_2) (boxSeg_sound r20_08_3), boxRow_of_segs (boxSeg_sound r20_09_0) (boxSeg_sound r20_09_1) (boxSeg_sound r20_09_2) (boxSeg_sound r20_09_3), boxRow_of_segs (boxSeg_sound r20_10_0) (boxSeg_sound r20_10_1) (boxSeg_sound r20_10_2) (boxSeg_sound r20_10_3), boxRow_of_segs (boxSeg_sound r20_11_0) (boxSeg_sound r20_11_1) (boxSeg_sound r20_11_2) (boxSeg_sound r20_11_3), boxRow_of_segs (boxSeg_sound r20_12_0) (boxSeg_sound r20_12_1) (boxSeg_sound r20_12_2) (boxSeg_sound r20_12_3), boxRow_of_segs (boxSeg_sound r20_13_0) (boxSeg_sound r20_13_1) (boxSeg_sound r20_13_2) (boxSeg_sound r20_13_3), boxRow_of_segs (boxSeg_sound r20_14_0) (boxSeg_sound r20_14_1) (boxSeg_sound r20_14_2) (boxSeg_sound r20_14_3), boxRow_of_segs (boxSeg_sound r20_15_0) (boxSeg_sound r20_15_1) (boxSeg_sound r20_15_2) (boxSeg_sound r20_15_3), boxRow_of_segs (boxSeg_sound r20_16_0) (boxSeg_sound r20_16_1) (boxSeg_sound r20_16_2) (boxSeg_sound r20_16_3), boxRow_of_segs (boxSeg_sound r20_17_0) (boxSeg_sound r20_17_1) (boxSeg_sound r20_17_2) (boxSeg_sound r20_17_3), boxRow_of_segs (boxSeg_sound r20_18_0) (boxSeg_sound r20_18_1) (boxSeg_sound r20_18_2) (boxSeg_sound r20_18_3), boxRow_of_segs (boxSeg_sound r20_19_0) (boxSeg_sound r20_19_1) (boxSeg_sound r20_19_2) (boxSeg_sound r20_19_3)]

end Erdos883.MidCerts.I33649
