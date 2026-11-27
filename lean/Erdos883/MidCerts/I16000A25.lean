import Erdos883.MidCerts.I16000A25P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 25` on `[16000, 25000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I16000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r25_16_0 : boxSegOK I mdl 25 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_16_1 : boxSegOK I mdl 25 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_16_2 : boxSegOK I mdl 25 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_16_3 : boxSegOK I mdl 25 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_17_0 : boxSegOK I mdl 25 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_17_1 : boxSegOK I mdl 25 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_17_2 : boxSegOK I mdl 25 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_17_3 : boxSegOK I mdl 25 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_18_0 : boxSegOK I mdl 25 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_18_1 : boxSegOK I mdl 25 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_18_2 : boxSegOK I mdl 25 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_18_3 : boxSegOK I mdl 25 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r25_19_0 : boxSegOK I mdl 25 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r25_19_1 : boxSegOK I mdl 25 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r25_19_2 : boxSegOK I mdl 25 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r25_19_3 : boxSegOK I mdl 25 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col25 : ∀ ib, ib ≤ 25 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 25 ib ic →
    BoxPasses I mdl 25 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r25_00_0) (boxSeg_sound r25_00_1) (boxSeg_sound r25_00_2) (boxSeg_sound r25_00_3), boxRow_of_segs (boxSeg_sound r25_01_0) (boxSeg_sound r25_01_1) (boxSeg_sound r25_01_2) (boxSeg_sound r25_01_3), boxRow_of_segs (boxSeg_sound r25_02_0) (boxSeg_sound r25_02_1) (boxSeg_sound r25_02_2) (boxSeg_sound r25_02_3), boxRow_of_segs (boxSeg_sound r25_03_0) (boxSeg_sound r25_03_1) (boxSeg_sound r25_03_2) (boxSeg_sound r25_03_3), boxRow_of_segs (boxSeg_sound r25_04_0) (boxSeg_sound r25_04_1) (boxSeg_sound r25_04_2) (boxSeg_sound r25_04_3), boxRow_of_segs (boxSeg_sound r25_05_0) (boxSeg_sound r25_05_1) (boxSeg_sound r25_05_2) (boxSeg_sound r25_05_3), boxRow_of_segs (boxSeg_sound r25_06_0) (boxSeg_sound r25_06_1) (boxSeg_sound r25_06_2) (boxSeg_sound r25_06_3), boxRow_of_segs (boxSeg_sound r25_07_0) (boxSeg_sound r25_07_1) (boxSeg_sound r25_07_2) (boxSeg_sound r25_07_3), boxRow_of_segs (boxSeg_sound r25_08_0) (boxSeg_sound r25_08_1) (boxSeg_sound r25_08_2) (boxSeg_sound r25_08_3), boxRow_of_segs (boxSeg_sound r25_09_0) (boxSeg_sound r25_09_1) (boxSeg_sound r25_09_2) (boxSeg_sound r25_09_3), boxRow_of_segs (boxSeg_sound r25_10_0) (boxSeg_sound r25_10_1) (boxSeg_sound r25_10_2) (boxSeg_sound r25_10_3), boxRow_of_segs (boxSeg_sound r25_11_0) (boxSeg_sound r25_11_1) (boxSeg_sound r25_11_2) (boxSeg_sound r25_11_3), boxRow_of_segs (boxSeg_sound r25_12_0) (boxSeg_sound r25_12_1) (boxSeg_sound r25_12_2) (boxSeg_sound r25_12_3), boxRow_of_segs (boxSeg_sound r25_13_0) (boxSeg_sound r25_13_1) (boxSeg_sound r25_13_2) (boxSeg_sound r25_13_3), boxRow_of_segs (boxSeg_sound r25_14_0) (boxSeg_sound r25_14_1) (boxSeg_sound r25_14_2) (boxSeg_sound r25_14_3), boxRow_of_segs (boxSeg_sound r25_15_0) (boxSeg_sound r25_15_1) (boxSeg_sound r25_15_2) (boxSeg_sound r25_15_3), boxRow_of_segs (boxSeg_sound r25_16_0) (boxSeg_sound r25_16_1) (boxSeg_sound r25_16_2) (boxSeg_sound r25_16_3), boxRow_of_segs (boxSeg_sound r25_17_0) (boxSeg_sound r25_17_1) (boxSeg_sound r25_17_2) (boxSeg_sound r25_17_3), boxRow_of_segs (boxSeg_sound r25_18_0) (boxSeg_sound r25_18_1) (boxSeg_sound r25_18_2) (boxSeg_sound r25_18_3), boxRow_of_segs (boxSeg_sound r25_19_0) (boxSeg_sound r25_19_1) (boxSeg_sound r25_19_2) (boxSeg_sound r25_19_3)]

end Erdos883.MidCerts.I16000
