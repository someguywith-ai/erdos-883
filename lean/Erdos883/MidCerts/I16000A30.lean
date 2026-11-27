import Erdos883.MidCerts.I16000A30P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 30` on `[16000, 25000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I16000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r30_16_0 : boxSegOK I mdl 30 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_16_1 : boxSegOK I mdl 30 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_16_2 : boxSegOK I mdl 30 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_16_3 : boxSegOK I mdl 30 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_17_0 : boxSegOK I mdl 30 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_17_1 : boxSegOK I mdl 30 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_17_2 : boxSegOK I mdl 30 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_17_3 : boxSegOK I mdl 30 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_18_0 : boxSegOK I mdl 30 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_18_1 : boxSegOK I mdl 30 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_18_2 : boxSegOK I mdl 30 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_18_3 : boxSegOK I mdl 30 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r30_19_0 : boxSegOK I mdl 30 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r30_19_1 : boxSegOK I mdl 30 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r30_19_2 : boxSegOK I mdl 30 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r30_19_3 : boxSegOK I mdl 30 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col30 : ∀ ib, ib ≤ 30 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 30 ib ic →
    BoxPasses I mdl 30 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r30_00_0) (boxSeg_sound r30_00_1) (boxSeg_sound r30_00_2) (boxSeg_sound r30_00_3), boxRow_of_segs (boxSeg_sound r30_01_0) (boxSeg_sound r30_01_1) (boxSeg_sound r30_01_2) (boxSeg_sound r30_01_3), boxRow_of_segs (boxSeg_sound r30_02_0) (boxSeg_sound r30_02_1) (boxSeg_sound r30_02_2) (boxSeg_sound r30_02_3), boxRow_of_segs (boxSeg_sound r30_03_0) (boxSeg_sound r30_03_1) (boxSeg_sound r30_03_2) (boxSeg_sound r30_03_3), boxRow_of_segs (boxSeg_sound r30_04_0) (boxSeg_sound r30_04_1) (boxSeg_sound r30_04_2) (boxSeg_sound r30_04_3), boxRow_of_segs (boxSeg_sound r30_05_0) (boxSeg_sound r30_05_1) (boxSeg_sound r30_05_2) (boxSeg_sound r30_05_3), boxRow_of_segs (boxSeg_sound r30_06_0) (boxSeg_sound r30_06_1) (boxSeg_sound r30_06_2) (boxSeg_sound r30_06_3), boxRow_of_segs (boxSeg_sound r30_07_0) (boxSeg_sound r30_07_1) (boxSeg_sound r30_07_2) (boxSeg_sound r30_07_3), boxRow_of_segs (boxSeg_sound r30_08_0) (boxSeg_sound r30_08_1) (boxSeg_sound r30_08_2) (boxSeg_sound r30_08_3), boxRow_of_segs (boxSeg_sound r30_09_0) (boxSeg_sound r30_09_1) (boxSeg_sound r30_09_2) (boxSeg_sound r30_09_3), boxRow_of_segs (boxSeg_sound r30_10_0) (boxSeg_sound r30_10_1) (boxSeg_sound r30_10_2) (boxSeg_sound r30_10_3), boxRow_of_segs (boxSeg_sound r30_11_0) (boxSeg_sound r30_11_1) (boxSeg_sound r30_11_2) (boxSeg_sound r30_11_3), boxRow_of_segs (boxSeg_sound r30_12_0) (boxSeg_sound r30_12_1) (boxSeg_sound r30_12_2) (boxSeg_sound r30_12_3), boxRow_of_segs (boxSeg_sound r30_13_0) (boxSeg_sound r30_13_1) (boxSeg_sound r30_13_2) (boxSeg_sound r30_13_3), boxRow_of_segs (boxSeg_sound r30_14_0) (boxSeg_sound r30_14_1) (boxSeg_sound r30_14_2) (boxSeg_sound r30_14_3), boxRow_of_segs (boxSeg_sound r30_15_0) (boxSeg_sound r30_15_1) (boxSeg_sound r30_15_2) (boxSeg_sound r30_15_3), boxRow_of_segs (boxSeg_sound r30_16_0) (boxSeg_sound r30_16_1) (boxSeg_sound r30_16_2) (boxSeg_sound r30_16_3), boxRow_of_segs (boxSeg_sound r30_17_0) (boxSeg_sound r30_17_1) (boxSeg_sound r30_17_2) (boxSeg_sound r30_17_3), boxRow_of_segs (boxSeg_sound r30_18_0) (boxSeg_sound r30_18_1) (boxSeg_sound r30_18_2) (boxSeg_sound r30_18_3), boxRow_of_segs (boxSeg_sound r30_19_0) (boxSeg_sound r30_19_1) (boxSeg_sound r30_19_2) (boxSeg_sound r30_19_3)]

end Erdos883.MidCerts.I16000
