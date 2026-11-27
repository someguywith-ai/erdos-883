import Erdos883.MidCerts.I25000A13P0

/-! Box rows `ib ∈ [8, 13]` of column `ia = 13` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r13_08_0 : boxSegOK I mdl 13 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_08_1 : boxSegOK I mdl 13 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_08_2 : boxSegOK I mdl 13 8 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r13_08_3 : boxSegOK I mdl 13 8 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r13_09_0 : boxSegOK I mdl 13 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_09_1 : boxSegOK I mdl 13 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_09_2 : boxSegOK I mdl 13 9 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r13_09_3 : boxSegOK I mdl 13 9 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r13_10_0 : boxSegOK I mdl 13 10 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_10_1 : boxSegOK I mdl 13 10 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_10_2 : boxSegOK I mdl 13 10 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r13_10_3 : boxSegOK I mdl 13 10 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 8, true), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r13_11_0 : boxSegOK I mdl 13 11 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_11_1 : boxSegOK I mdl 13 11 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_11_2 : boxSegOK I mdl 13 11 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 10, false), (12, Kind.TU, 9, true)] = true := by
  decide +kernel

theorem r13_11_3 : boxSegOK I mdl 13 11 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r13_12_0 : boxSegOK I mdl 13 12 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_12_1 : boxSegOK I mdl 13 12 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_12_2 : boxSegOK I mdl 13 12 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r13_12_3 : boxSegOK I mdl 13 12 15
    [(12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r13_13_0 : boxSegOK I mdl 13 13 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_13_1 : boxSegOK I mdl 13 13 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_13_2 : boxSegOK I mdl 13 13 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_13_3 : boxSegOK I mdl 13 13 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 12, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col13 : ∀ ib, ib ≤ 13 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 13 ib ic →
    BoxPasses I mdl 13 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r13_00_0) (boxSeg_sound r13_00_1) (boxSeg_sound r13_00_2) (boxSeg_sound r13_00_3), boxRow_of_segs (boxSeg_sound r13_01_0) (boxSeg_sound r13_01_1) (boxSeg_sound r13_01_2) (boxSeg_sound r13_01_3), boxRow_of_segs (boxSeg_sound r13_02_0) (boxSeg_sound r13_02_1) (boxSeg_sound r13_02_2) (boxSeg_sound r13_02_3), boxRow_of_segs (boxSeg_sound r13_03_0) (boxSeg_sound r13_03_1) (boxSeg_sound r13_03_2) (boxSeg_sound r13_03_3), boxRow_of_segs (boxSeg_sound r13_04_0) (boxSeg_sound r13_04_1) (boxSeg_sound r13_04_2) (boxSeg_sound r13_04_3), boxRow_of_segs (boxSeg_sound r13_05_0) (boxSeg_sound r13_05_1) (boxSeg_sound r13_05_2) (boxSeg_sound r13_05_3), boxRow_of_segs (boxSeg_sound r13_06_0) (boxSeg_sound r13_06_1) (boxSeg_sound r13_06_2) (boxSeg_sound r13_06_3), boxRow_of_segs (boxSeg_sound r13_07_0) (boxSeg_sound r13_07_1) (boxSeg_sound r13_07_2) (boxSeg_sound r13_07_3), boxRow_of_segs (boxSeg_sound r13_08_0) (boxSeg_sound r13_08_1) (boxSeg_sound r13_08_2) (boxSeg_sound r13_08_3), boxRow_of_segs (boxSeg_sound r13_09_0) (boxSeg_sound r13_09_1) (boxSeg_sound r13_09_2) (boxSeg_sound r13_09_3), boxRow_of_segs (boxSeg_sound r13_10_0) (boxSeg_sound r13_10_1) (boxSeg_sound r13_10_2) (boxSeg_sound r13_10_3), boxRow_of_segs (boxSeg_sound r13_11_0) (boxSeg_sound r13_11_1) (boxSeg_sound r13_11_2) (boxSeg_sound r13_11_3), boxRow_of_segs (boxSeg_sound r13_12_0) (boxSeg_sound r13_12_1) (boxSeg_sound r13_12_2) (boxSeg_sound r13_12_3), boxRow_of_segs (boxSeg_sound r13_13_0) (boxSeg_sound r13_13_1) (boxSeg_sound r13_13_2) (boxSeg_sound r13_13_3)]

end Erdos883.MidCerts.I25000
