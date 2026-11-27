import Erdos883.MidCerts.I50000A09P0

/-! Box rows `ib ∈ [8, 9]` of column `ia = 9` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r09_08_0 : boxSegOK I mdl 9 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_08_1 : boxSegOK I mdl 9 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r09_08_2 : boxSegOK I mdl 9 8 10
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 10, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r09_08_3 : boxSegOK I mdl 9 8 15
    [(12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 8, false), (12, Kind.TU, 9, false), (12, Kind.TU, 0, false)] = true := by
  decide +kernel

theorem r09_09_0 : boxSegOK I mdl 9 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r09_09_1 : boxSegOK I mdl 9 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r09_09_2 : boxSegOK I mdl 9 9 10
    [(12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false), (12, Kind.TU, 9, false)] = true := by
  decide +kernel

theorem r09_09_3 : boxSegOK I mdl 9 9 15
    [(12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 10, false), (12, Kind.TU, 0, false), (12, Kind.UU, 0, false)] = true := by
  decide +kernel

theorem col09 : ∀ ib, ib ≤ 9 → ib ≤ 19 → ∀ ic, ic ≤ 19 → ¬ StripBox 9 ib ic →
    BoxPasses I mdl 9 ib ic := by
  intro ib h1 h2
  interval_cases ib
  exacts [boxRow_of_segs (boxSeg_sound r09_00_0) (boxSeg_sound r09_00_1) (boxSeg_sound r09_00_2) (boxSeg_sound r09_00_3), boxRow_of_segs (boxSeg_sound r09_01_0) (boxSeg_sound r09_01_1) (boxSeg_sound r09_01_2) (boxSeg_sound r09_01_3), boxRow_of_segs (boxSeg_sound r09_02_0) (boxSeg_sound r09_02_1) (boxSeg_sound r09_02_2) (boxSeg_sound r09_02_3), boxRow_of_segs (boxSeg_sound r09_03_0) (boxSeg_sound r09_03_1) (boxSeg_sound r09_03_2) (boxSeg_sound r09_03_3), boxRow_of_segs (boxSeg_sound r09_04_0) (boxSeg_sound r09_04_1) (boxSeg_sound r09_04_2) (boxSeg_sound r09_04_3), boxRow_of_segs (boxSeg_sound r09_05_0) (boxSeg_sound r09_05_1) (boxSeg_sound r09_05_2) (boxSeg_sound r09_05_3), boxRow_of_segs (boxSeg_sound r09_06_0) (boxSeg_sound r09_06_1) (boxSeg_sound r09_06_2) (boxSeg_sound r09_06_3), boxRow_of_segs (boxSeg_sound r09_07_0) (boxSeg_sound r09_07_1) (boxSeg_sound r09_07_2) (boxSeg_sound r09_07_3), boxRow_of_segs (boxSeg_sound r09_08_0) (boxSeg_sound r09_08_1) (boxSeg_sound r09_08_2) (boxSeg_sound r09_08_3), boxRow_of_segs (boxSeg_sound r09_09_0) (boxSeg_sound r09_09_1) (boxSeg_sound r09_09_2) (boxSeg_sound r09_09_3)]

end Erdos883.MidCerts.I50000
