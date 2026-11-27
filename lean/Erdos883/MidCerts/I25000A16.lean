import Erdos883.MidCerts.I25000A16P1

/-! Box rows `ib ∈ [16, 16]` of column `ia = 16` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r16_16_0 : boxSegOK I mdl 16 16 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r16_16_1 : boxSegOK I mdl 16 16 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r16_16_2 : boxSegOK I mdl 16 16 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r16_16_3 : boxSegOK I mdl 16 16 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col16 : ∀ ib, ib ≤ 16 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 16 ib ic →
    BoxPasses I mdl 16 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r16_00_0) (boxSeg_sound r16_00_1) (boxSeg_sound r16_00_2) (boxSeg_sound r16_00_3), boxRow_of_segs (boxSeg_sound r16_01_0) (boxSeg_sound r16_01_1) (boxSeg_sound r16_01_2) (boxSeg_sound r16_01_3), boxRow_of_segs (boxSeg_sound r16_02_0) (boxSeg_sound r16_02_1) (boxSeg_sound r16_02_2) (boxSeg_sound r16_02_3), boxRow_of_segs (boxSeg_sound r16_03_0) (boxSeg_sound r16_03_1) (boxSeg_sound r16_03_2) (boxSeg_sound r16_03_3), boxRow_of_segs (boxSeg_sound r16_04_0) (boxSeg_sound r16_04_1) (boxSeg_sound r16_04_2) (boxSeg_sound r16_04_3), boxRow_of_segs (boxSeg_sound r16_05_0) (boxSeg_sound r16_05_1) (boxSeg_sound r16_05_2) (boxSeg_sound r16_05_3), boxRow_of_segs (boxSeg_sound r16_06_0) (boxSeg_sound r16_06_1) (boxSeg_sound r16_06_2) (boxSeg_sound r16_06_3), boxRow_of_segs (boxSeg_sound r16_07_0) (boxSeg_sound r16_07_1) (boxSeg_sound r16_07_2) (boxSeg_sound r16_07_3), boxRow_of_segs (boxSeg_sound r16_08_0) (boxSeg_sound r16_08_1) (boxSeg_sound r16_08_2) (boxSeg_sound r16_08_3), boxRow_of_segs (boxSeg_sound r16_09_0) (boxSeg_sound r16_09_1) (boxSeg_sound r16_09_2) (boxSeg_sound r16_09_3), boxRow_of_segs (boxSeg_sound r16_10_0) (boxSeg_sound r16_10_1) (boxSeg_sound r16_10_2) (boxSeg_sound r16_10_3), boxRow_of_segs (boxSeg_sound r16_11_0) (boxSeg_sound r16_11_1) (boxSeg_sound r16_11_2) (boxSeg_sound r16_11_3), boxRow_of_segs (boxSeg_sound r16_12_0) (boxSeg_sound r16_12_1) (boxSeg_sound r16_12_2) (boxSeg_sound r16_12_3), boxRow_of_segs (boxSeg_sound r16_13_0) (boxSeg_sound r16_13_1) (boxSeg_sound r16_13_2) (boxSeg_sound r16_13_3), boxRow_of_segs (boxSeg_sound r16_14_0) (boxSeg_sound r16_14_1) (boxSeg_sound r16_14_2) (boxSeg_sound r16_14_3), boxRow_of_segs (boxSeg_sound r16_15_0) (boxSeg_sound r16_15_1) (boxSeg_sound r16_15_2) (boxSeg_sound r16_15_3), boxRow_of_segs (boxSeg_sound r16_16_0) (boxSeg_sound r16_16_1) (boxSeg_sound r16_16_2) (boxSeg_sound r16_16_3)]

end Erdos883.MidCerts.I25000
