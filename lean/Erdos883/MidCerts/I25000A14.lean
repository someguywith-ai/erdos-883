import Erdos883.MidCerts.I25000A14P0

/-! Box rows `ib ∈ [8, 14]` of column `ia = 14` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r14_08_0 : boxSegOK I mdl 14 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_08_1 : boxSegOK I mdl 14 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_08_2 : boxSegOK I mdl 14 8 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_08_3 : boxSegOK I mdl 14 8 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r14_09_0 : boxSegOK I mdl 14 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_09_1 : boxSegOK I mdl 14 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_09_2 : boxSegOK I mdl 14 9 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r14_09_3 : boxSegOK I mdl 14 9 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r14_10_0 : boxSegOK I mdl 14 10 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_10_1 : boxSegOK I mdl 14 10 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_10_2 : boxSegOK I mdl 14 10 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r14_10_3 : boxSegOK I mdl 14 10 15
    [(12, Kind.TU, 8, true), (12, Kind.TU, 8, true), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r14_11_0 : boxSegOK I mdl 14 11 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_11_1 : boxSegOK I mdl 14 11 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_11_2 : boxSegOK I mdl 14 11 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r14_11_3 : boxSegOK I mdl 14 11 15
    [(12, Kind.TU, 8, true), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r14_12_0 : boxSegOK I mdl 14 12 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_12_1 : boxSegOK I mdl 14 12 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_12_2 : boxSegOK I mdl 14 12 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r14_12_3 : boxSegOK I mdl 14 12 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r14_13_0 : boxSegOK I mdl 14 13 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_13_1 : boxSegOK I mdl 14 13 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_13_2 : boxSegOK I mdl 14 13 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_13_3 : boxSegOK I mdl 14 13 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r14_14_0 : boxSegOK I mdl 14 14 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_14_1 : boxSegOK I mdl 14 14 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_14_2 : boxSegOK I mdl 14 14 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 11, false)] = true := by
  decide +kernel

theorem r14_14_3 : boxSegOK I mdl 14 14 15
    [(12, Kind.TU, 11, false), (12, Kind.UU, 11, false), (12, Kind.UU, 12, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col14 : ∀ ib, ib ≤ 14 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 14 ib ic →
    BoxPasses I mdl 14 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r14_00_0) (boxSeg_sound r14_00_1) (boxSeg_sound r14_00_2) (boxSeg_sound r14_00_3), boxRow_of_segs (boxSeg_sound r14_01_0) (boxSeg_sound r14_01_1) (boxSeg_sound r14_01_2) (boxSeg_sound r14_01_3), boxRow_of_segs (boxSeg_sound r14_02_0) (boxSeg_sound r14_02_1) (boxSeg_sound r14_02_2) (boxSeg_sound r14_02_3), boxRow_of_segs (boxSeg_sound r14_03_0) (boxSeg_sound r14_03_1) (boxSeg_sound r14_03_2) (boxSeg_sound r14_03_3), boxRow_of_segs (boxSeg_sound r14_04_0) (boxSeg_sound r14_04_1) (boxSeg_sound r14_04_2) (boxSeg_sound r14_04_3), boxRow_of_segs (boxSeg_sound r14_05_0) (boxSeg_sound r14_05_1) (boxSeg_sound r14_05_2) (boxSeg_sound r14_05_3), boxRow_of_segs (boxSeg_sound r14_06_0) (boxSeg_sound r14_06_1) (boxSeg_sound r14_06_2) (boxSeg_sound r14_06_3), boxRow_of_segs (boxSeg_sound r14_07_0) (boxSeg_sound r14_07_1) (boxSeg_sound r14_07_2) (boxSeg_sound r14_07_3), boxRow_of_segs (boxSeg_sound r14_08_0) (boxSeg_sound r14_08_1) (boxSeg_sound r14_08_2) (boxSeg_sound r14_08_3), boxRow_of_segs (boxSeg_sound r14_09_0) (boxSeg_sound r14_09_1) (boxSeg_sound r14_09_2) (boxSeg_sound r14_09_3), boxRow_of_segs (boxSeg_sound r14_10_0) (boxSeg_sound r14_10_1) (boxSeg_sound r14_10_2) (boxSeg_sound r14_10_3), boxRow_of_segs (boxSeg_sound r14_11_0) (boxSeg_sound r14_11_1) (boxSeg_sound r14_11_2) (boxSeg_sound r14_11_3), boxRow_of_segs (boxSeg_sound r14_12_0) (boxSeg_sound r14_12_1) (boxSeg_sound r14_12_2) (boxSeg_sound r14_12_3), boxRow_of_segs (boxSeg_sound r14_13_0) (boxSeg_sound r14_13_1) (boxSeg_sound r14_13_2) (boxSeg_sound r14_13_3), boxRow_of_segs (boxSeg_sound r14_14_0) (boxSeg_sound r14_14_1) (boxSeg_sound r14_14_2) (boxSeg_sound r14_14_3)]

end Erdos883.MidCerts.I25000
