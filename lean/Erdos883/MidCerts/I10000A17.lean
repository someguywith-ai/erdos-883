import Erdos883.MidCerts.I10000A17P1

/-! Box rows `ib ∈ [16, 17]` of column `ia = 17` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r17_16_0 : boxSegOK I mdl 17 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_16_1 : boxSegOK I mdl 17 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_16_2 : boxSegOK I mdl 17 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_16_3 : boxSegOK I mdl 17 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.UU, 10, false), (25, Kind.UU, 12, false), (25, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem r17_17_0 : boxSegOK I mdl 17 17 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_17_1 : boxSegOK I mdl 17 17 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_17_2 : boxSegOK I mdl 17 17 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_17_3 : boxSegOK I mdl 17 17 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.UU, 12, false), (25, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col17 : ∀ ib, ib ≤ 17 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 17 ib ic →
    BoxPasses I mdl 17 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r17_00_0) (boxSeg_sound r17_00_1) (boxSeg_sound r17_00_2) (boxSeg_sound r17_00_3), boxRow_of_segs (boxSeg_sound r17_01_0) (boxSeg_sound r17_01_1) (boxSeg_sound r17_01_2) (boxSeg_sound r17_01_3), boxRow_of_segs (boxSeg_sound r17_02_0) (boxSeg_sound r17_02_1) (boxSeg_sound r17_02_2) (boxSeg_sound r17_02_3), boxRow_of_segs (boxSeg_sound r17_03_0) (boxSeg_sound r17_03_1) (boxSeg_sound r17_03_2) (boxSeg_sound r17_03_3), boxRow_of_segs (boxSeg_sound r17_04_0) (boxSeg_sound r17_04_1) (boxSeg_sound r17_04_2) (boxSeg_sound r17_04_3), boxRow_of_segs (boxSeg_sound r17_05_0) (boxSeg_sound r17_05_1) (boxSeg_sound r17_05_2) (boxSeg_sound r17_05_3), boxRow_of_segs (boxSeg_sound r17_06_0) (boxSeg_sound r17_06_1) (boxSeg_sound r17_06_2) (boxSeg_sound r17_06_3), boxRow_of_segs (boxSeg_sound r17_07_0) (boxSeg_sound r17_07_1) (boxSeg_sound r17_07_2) (boxSeg_sound r17_07_3), boxRow_of_segs (boxSeg_sound r17_08_0) (boxSeg_sound r17_08_1) (boxSeg_sound r17_08_2) (boxSeg_sound r17_08_3), boxRow_of_segs (boxSeg_sound r17_09_0) (boxSeg_sound r17_09_1) (boxSeg_sound r17_09_2) (boxSeg_sound r17_09_3), boxRow_of_segs (boxSeg_sound r17_10_0) (boxSeg_sound r17_10_1) (boxSeg_sound r17_10_2) (boxSeg_sound r17_10_3), boxRow_of_segs (boxSeg_sound r17_11_0) (boxSeg_sound r17_11_1) (boxSeg_sound r17_11_2) (boxSeg_sound r17_11_3), boxRow_of_segs (boxSeg_sound r17_12_0) (boxSeg_sound r17_12_1) (boxSeg_sound r17_12_2) (boxSeg_sound r17_12_3), boxRow_of_segs (boxSeg_sound r17_13_0) (boxSeg_sound r17_13_1) (boxSeg_sound r17_13_2) (boxSeg_sound r17_13_3), boxRow_of_segs (boxSeg_sound r17_14_0) (boxSeg_sound r17_14_1) (boxSeg_sound r17_14_2) (boxSeg_sound r17_14_3), boxRow_of_segs (boxSeg_sound r17_15_0) (boxSeg_sound r17_15_1) (boxSeg_sound r17_15_2) (boxSeg_sound r17_15_3), boxRow_of_segs (boxSeg_sound r17_16_0) (boxSeg_sound r17_16_1) (boxSeg_sound r17_16_2) (boxSeg_sound r17_16_3), boxRow_of_segs (boxSeg_sound r17_17_0) (boxSeg_sound r17_17_1) (boxSeg_sound r17_17_2) (boxSeg_sound r17_17_3)]

end Erdos883.MidCerts.I10000
