import Erdos883.MidCerts.I25000A15P0

/-! Box rows `ib ∈ [8, 15]` of column `ia = 15` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r15_08_0 : boxSegOK I mdl 15 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_08_1 : boxSegOK I mdl 15 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_08_2 : boxSegOK I mdl 15 8 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_08_3 : boxSegOK I mdl 15 8 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r15_09_0 : boxSegOK I mdl 15 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_09_1 : boxSegOK I mdl 15 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_09_2 : boxSegOK I mdl 15 9 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_09_3 : boxSegOK I mdl 15 9 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r15_10_0 : boxSegOK I mdl 15 10 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_10_1 : boxSegOK I mdl 15 10 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_10_2 : boxSegOK I mdl 15 10 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_10_3 : boxSegOK I mdl 15 10 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r15_11_0 : boxSegOK I mdl 15 11 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_11_1 : boxSegOK I mdl 15 11 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_11_2 : boxSegOK I mdl 15 11 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_11_3 : boxSegOK I mdl 15 11 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r15_12_0 : boxSegOK I mdl 15 12 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_12_1 : boxSegOK I mdl 15 12 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_12_2 : boxSegOK I mdl 15 12 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_12_3 : boxSegOK I mdl 15 12 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 9, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r15_13_0 : boxSegOK I mdl 15 13 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_13_1 : boxSegOK I mdl 15 13 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_13_2 : boxSegOK I mdl 15 13 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_13_3 : boxSegOK I mdl 15 13 15
    [(12, Kind.TU, 10, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.UU, 8, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r15_14_0 : boxSegOK I mdl 15 14 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_14_1 : boxSegOK I mdl 15 14 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_14_2 : boxSegOK I mdl 15 14 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_14_3 : boxSegOK I mdl 15 14 15
    [(12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 12, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r15_15_0 : boxSegOK I mdl 15 15 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_15_1 : boxSegOK I mdl 15 15 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_15_2 : boxSegOK I mdl 15 15 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_15_3 : boxSegOK I mdl 15 15 15
    [(12, Kind.UU, 10, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col15 : ∀ ib, ib ≤ 15 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 15 ib ic →
    BoxPasses I mdl 15 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r15_00_0) (boxSeg_sound r15_00_1) (boxSeg_sound r15_00_2) (boxSeg_sound r15_00_3), boxRow_of_segs (boxSeg_sound r15_01_0) (boxSeg_sound r15_01_1) (boxSeg_sound r15_01_2) (boxSeg_sound r15_01_3), boxRow_of_segs (boxSeg_sound r15_02_0) (boxSeg_sound r15_02_1) (boxSeg_sound r15_02_2) (boxSeg_sound r15_02_3), boxRow_of_segs (boxSeg_sound r15_03_0) (boxSeg_sound r15_03_1) (boxSeg_sound r15_03_2) (boxSeg_sound r15_03_3), boxRow_of_segs (boxSeg_sound r15_04_0) (boxSeg_sound r15_04_1) (boxSeg_sound r15_04_2) (boxSeg_sound r15_04_3), boxRow_of_segs (boxSeg_sound r15_05_0) (boxSeg_sound r15_05_1) (boxSeg_sound r15_05_2) (boxSeg_sound r15_05_3), boxRow_of_segs (boxSeg_sound r15_06_0) (boxSeg_sound r15_06_1) (boxSeg_sound r15_06_2) (boxSeg_sound r15_06_3), boxRow_of_segs (boxSeg_sound r15_07_0) (boxSeg_sound r15_07_1) (boxSeg_sound r15_07_2) (boxSeg_sound r15_07_3), boxRow_of_segs (boxSeg_sound r15_08_0) (boxSeg_sound r15_08_1) (boxSeg_sound r15_08_2) (boxSeg_sound r15_08_3), boxRow_of_segs (boxSeg_sound r15_09_0) (boxSeg_sound r15_09_1) (boxSeg_sound r15_09_2) (boxSeg_sound r15_09_3), boxRow_of_segs (boxSeg_sound r15_10_0) (boxSeg_sound r15_10_1) (boxSeg_sound r15_10_2) (boxSeg_sound r15_10_3), boxRow_of_segs (boxSeg_sound r15_11_0) (boxSeg_sound r15_11_1) (boxSeg_sound r15_11_2) (boxSeg_sound r15_11_3), boxRow_of_segs (boxSeg_sound r15_12_0) (boxSeg_sound r15_12_1) (boxSeg_sound r15_12_2) (boxSeg_sound r15_12_3), boxRow_of_segs (boxSeg_sound r15_13_0) (boxSeg_sound r15_13_1) (boxSeg_sound r15_13_2) (boxSeg_sound r15_13_3), boxRow_of_segs (boxSeg_sound r15_14_0) (boxSeg_sound r15_14_1) (boxSeg_sound r15_14_2) (boxSeg_sound r15_14_3), boxRow_of_segs (boxSeg_sound r15_15_0) (boxSeg_sound r15_15_1) (boxSeg_sound r15_15_2) (boxSeg_sound r15_15_3)]

end Erdos883.MidCerts.I25000
