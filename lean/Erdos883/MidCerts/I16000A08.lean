import Erdos883.MidCerts.I16000A08P0

/-! Box rows `ib ∈ [8, 8]` of column `ia = 8` on `[16000, 25000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I16000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r08_08_0 : boxSegOK I mdl 8 8 0
    [(12, Kind.TU, 10, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r08_08_1 : boxSegOK I mdl 8 8 5
    [(12, Kind.TU, 11, true), (12, Kind.TU, 11, true), (12, Kind.TU, 11, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r08_08_2 : boxSegOK I mdl 8 8 10
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r08_08_3 : boxSegOK I mdl 8 8 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 8, false), (12, Kind.TU, 9, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col08 : ∀ ib, ib ≤ 8 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 8 ib ic →
    BoxPasses I mdl 8 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r08_00_0) (boxSeg_sound r08_00_1) (boxSeg_sound r08_00_2) (boxSeg_sound r08_00_3), boxRow_of_segs (boxSeg_sound r08_01_0) (boxSeg_sound r08_01_1) (boxSeg_sound r08_01_2) (boxSeg_sound r08_01_3), boxRow_of_segs (boxSeg_sound r08_02_0) (boxSeg_sound r08_02_1) (boxSeg_sound r08_02_2) (boxSeg_sound r08_02_3), boxRow_of_segs (boxSeg_sound r08_03_0) (boxSeg_sound r08_03_1) (boxSeg_sound r08_03_2) (boxSeg_sound r08_03_3), boxRow_of_segs (boxSeg_sound r08_04_0) (boxSeg_sound r08_04_1) (boxSeg_sound r08_04_2) (boxSeg_sound r08_04_3), boxRow_of_segs (boxSeg_sound r08_05_0) (boxSeg_sound r08_05_1) (boxSeg_sound r08_05_2) (boxSeg_sound r08_05_3), boxRow_of_segs (boxSeg_sound r08_06_0) (boxSeg_sound r08_06_1) (boxSeg_sound r08_06_2) (boxSeg_sound r08_06_3), boxRow_of_segs (boxSeg_sound r08_07_0) (boxSeg_sound r08_07_1) (boxSeg_sound r08_07_2) (boxSeg_sound r08_07_3), boxRow_of_segs (boxSeg_sound r08_08_0) (boxSeg_sound r08_08_1) (boxSeg_sound r08_08_2) (boxSeg_sound r08_08_3)]

end Erdos883.MidCerts.I16000
