import Erdos883.MidCerts.I16000A21P1

/-! Box rows `ib ∈ [16, 19]` of column `ia = 21` on `[16000, 25000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I16000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r21_16_0 : boxSegOK I mdl 21 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_16_1 : boxSegOK I mdl 21 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_16_2 : boxSegOK I mdl 21 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_16_3 : boxSegOK I mdl 21 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_17_0 : boxSegOK I mdl 21 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_17_1 : boxSegOK I mdl 21 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_17_2 : boxSegOK I mdl 21 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_17_3 : boxSegOK I mdl 21 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_18_0 : boxSegOK I mdl 21 18 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_18_1 : boxSegOK I mdl 21 18 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_18_2 : boxSegOK I mdl 21 18 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_18_3 : boxSegOK I mdl 21 18 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r21_19_0 : boxSegOK I mdl 21 19 0
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r21_19_1 : boxSegOK I mdl 21 19 5
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r21_19_2 : boxSegOK I mdl 21 19 10
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r21_19_3 : boxSegOK I mdl 21 19 15
    [(12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col21 : ∀ ib, ib ≤ 21 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 21 ib ic →
    BoxPasses I mdl 21 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r21_00_0) (boxSeg_sound r21_00_1) (boxSeg_sound r21_00_2) (boxSeg_sound r21_00_3), boxRow_of_segs (boxSeg_sound r21_01_0) (boxSeg_sound r21_01_1) (boxSeg_sound r21_01_2) (boxSeg_sound r21_01_3), boxRow_of_segs (boxSeg_sound r21_02_0) (boxSeg_sound r21_02_1) (boxSeg_sound r21_02_2) (boxSeg_sound r21_02_3), boxRow_of_segs (boxSeg_sound r21_03_0) (boxSeg_sound r21_03_1) (boxSeg_sound r21_03_2) (boxSeg_sound r21_03_3), boxRow_of_segs (boxSeg_sound r21_04_0) (boxSeg_sound r21_04_1) (boxSeg_sound r21_04_2) (boxSeg_sound r21_04_3), boxRow_of_segs (boxSeg_sound r21_05_0) (boxSeg_sound r21_05_1) (boxSeg_sound r21_05_2) (boxSeg_sound r21_05_3), boxRow_of_segs (boxSeg_sound r21_06_0) (boxSeg_sound r21_06_1) (boxSeg_sound r21_06_2) (boxSeg_sound r21_06_3), boxRow_of_segs (boxSeg_sound r21_07_0) (boxSeg_sound r21_07_1) (boxSeg_sound r21_07_2) (boxSeg_sound r21_07_3), boxRow_of_segs (boxSeg_sound r21_08_0) (boxSeg_sound r21_08_1) (boxSeg_sound r21_08_2) (boxSeg_sound r21_08_3), boxRow_of_segs (boxSeg_sound r21_09_0) (boxSeg_sound r21_09_1) (boxSeg_sound r21_09_2) (boxSeg_sound r21_09_3), boxRow_of_segs (boxSeg_sound r21_10_0) (boxSeg_sound r21_10_1) (boxSeg_sound r21_10_2) (boxSeg_sound r21_10_3), boxRow_of_segs (boxSeg_sound r21_11_0) (boxSeg_sound r21_11_1) (boxSeg_sound r21_11_2) (boxSeg_sound r21_11_3), boxRow_of_segs (boxSeg_sound r21_12_0) (boxSeg_sound r21_12_1) (boxSeg_sound r21_12_2) (boxSeg_sound r21_12_3), boxRow_of_segs (boxSeg_sound r21_13_0) (boxSeg_sound r21_13_1) (boxSeg_sound r21_13_2) (boxSeg_sound r21_13_3), boxRow_of_segs (boxSeg_sound r21_14_0) (boxSeg_sound r21_14_1) (boxSeg_sound r21_14_2) (boxSeg_sound r21_14_3), boxRow_of_segs (boxSeg_sound r21_15_0) (boxSeg_sound r21_15_1) (boxSeg_sound r21_15_2) (boxSeg_sound r21_15_3), boxRow_of_segs (boxSeg_sound r21_16_0) (boxSeg_sound r21_16_1) (boxSeg_sound r21_16_2) (boxSeg_sound r21_16_3), boxRow_of_segs (boxSeg_sound r21_17_0) (boxSeg_sound r21_17_1) (boxSeg_sound r21_17_2) (boxSeg_sound r21_17_3), boxRow_of_segs (boxSeg_sound r21_18_0) (boxSeg_sound r21_18_1) (boxSeg_sound r21_18_2) (boxSeg_sound r21_18_3), boxRow_of_segs (boxSeg_sound r21_19_0) (boxSeg_sound r21_19_1) (boxSeg_sound r21_19_2) (boxSeg_sound r21_19_3)]

end Erdos883.MidCerts.I16000
