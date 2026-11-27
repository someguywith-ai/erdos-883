import Erdos883.MidCerts.I50000A12P0

/-! Box rows `ib ∈ [8, 12]` of column `ia = 12` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r12_08_0 : boxSegOK I mdl 12 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_08_1 : boxSegOK I mdl 12 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_08_2 : boxSegOK I mdl 12 8 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r12_08_3 : boxSegOK I mdl 12 8 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r12_09_0 : boxSegOK I mdl 12 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_09_1 : boxSegOK I mdl 12 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_09_2 : boxSegOK I mdl 12 9 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r12_09_3 : boxSegOK I mdl 12 9 15
    [(12, Kind.TU, 8, true), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r12_10_0 : boxSegOK I mdl 12 10 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_10_1 : boxSegOK I mdl 12 10 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_10_2 : boxSegOK I mdl 12 10 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, true), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r12_10_3 : boxSegOK I mdl 12 10 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 8, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r12_11_0 : boxSegOK I mdl 12 11 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_11_1 : boxSegOK I mdl 12 11 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_11_2 : boxSegOK I mdl 12 11 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r12_11_3 : boxSegOK I mdl 12 11 15
    [(12, Kind.TU, 10, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 8, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r12_12_0 : boxSegOK I mdl 12 12 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_12_1 : boxSegOK I mdl 12 12 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r12_12_2 : boxSegOK I mdl 12 12 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r12_12_3 : boxSegOK I mdl 12 12 15
    [(12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col12 : ∀ ib, ib ≤ 12 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 12 ib ic →
    BoxPasses I mdl 12 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r12_00_0) (boxSeg_sound r12_00_1) (boxSeg_sound r12_00_2) (boxSeg_sound r12_00_3), boxRow_of_segs (boxSeg_sound r12_01_0) (boxSeg_sound r12_01_1) (boxSeg_sound r12_01_2) (boxSeg_sound r12_01_3), boxRow_of_segs (boxSeg_sound r12_02_0) (boxSeg_sound r12_02_1) (boxSeg_sound r12_02_2) (boxSeg_sound r12_02_3), boxRow_of_segs (boxSeg_sound r12_03_0) (boxSeg_sound r12_03_1) (boxSeg_sound r12_03_2) (boxSeg_sound r12_03_3), boxRow_of_segs (boxSeg_sound r12_04_0) (boxSeg_sound r12_04_1) (boxSeg_sound r12_04_2) (boxSeg_sound r12_04_3), boxRow_of_segs (boxSeg_sound r12_05_0) (boxSeg_sound r12_05_1) (boxSeg_sound r12_05_2) (boxSeg_sound r12_05_3), boxRow_of_segs (boxSeg_sound r12_06_0) (boxSeg_sound r12_06_1) (boxSeg_sound r12_06_2) (boxSeg_sound r12_06_3), boxRow_of_segs (boxSeg_sound r12_07_0) (boxSeg_sound r12_07_1) (boxSeg_sound r12_07_2) (boxSeg_sound r12_07_3), boxRow_of_segs (boxSeg_sound r12_08_0) (boxSeg_sound r12_08_1) (boxSeg_sound r12_08_2) (boxSeg_sound r12_08_3), boxRow_of_segs (boxSeg_sound r12_09_0) (boxSeg_sound r12_09_1) (boxSeg_sound r12_09_2) (boxSeg_sound r12_09_3), boxRow_of_segs (boxSeg_sound r12_10_0) (boxSeg_sound r12_10_1) (boxSeg_sound r12_10_2) (boxSeg_sound r12_10_3), boxRow_of_segs (boxSeg_sound r12_11_0) (boxSeg_sound r12_11_1) (boxSeg_sound r12_11_2) (boxSeg_sound r12_11_3), boxRow_of_segs (boxSeg_sound r12_12_0) (boxSeg_sound r12_12_1) (boxSeg_sound r12_12_2) (boxSeg_sound r12_12_3)]

end Erdos883.MidCerts.I50000
