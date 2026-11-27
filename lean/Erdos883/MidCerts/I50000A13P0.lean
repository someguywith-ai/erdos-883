import Erdos883.MidCerts.I50000

/-! Box rows `ib ∈ [0, 7]` of column `ia = 13` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r13_00_0 : boxSegOK I mdl 13 0 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_00_1 : boxSegOK I mdl 13 0 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_00_2 : boxSegOK I mdl 13 0 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 7, true), (12, Kind.TU, 10, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_00_3 : boxSegOK I mdl 13 0 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_01_0 : boxSegOK I mdl 13 1 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_01_1 : boxSegOK I mdl 13 1 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_01_2 : boxSegOK I mdl 13 1 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_01_3 : boxSegOK I mdl 13 1 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r13_02_0 : boxSegOK I mdl 13 2 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_02_1 : boxSegOK I mdl 13 2 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_02_2 : boxSegOK I mdl 13 2 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 10, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_02_3 : boxSegOK I mdl 13 2 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r13_03_0 : boxSegOK I mdl 13 3 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_03_1 : boxSegOK I mdl 13 3 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_03_2 : boxSegOK I mdl 13 3 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_03_3 : boxSegOK I mdl 13 3 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r13_04_0 : boxSegOK I mdl 13 4 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_04_1 : boxSegOK I mdl 13 4 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_04_2 : boxSegOK I mdl 13 4 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_04_3 : boxSegOK I mdl 13 4 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r13_05_0 : boxSegOK I mdl 13 5 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_05_1 : boxSegOK I mdl 13 5 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_05_2 : boxSegOK I mdl 13 5 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_05_3 : boxSegOK I mdl 13 5 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r13_06_0 : boxSegOK I mdl 13 6 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_06_1 : boxSegOK I mdl 13 6 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_06_2 : boxSegOK I mdl 13 6 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r13_06_3 : boxSegOK I mdl 13 6 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r13_07_0 : boxSegOK I mdl 13 7 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_07_1 : boxSegOK I mdl 13 7 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r13_07_2 : boxSegOK I mdl 13 7 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r13_07_3 : boxSegOK I mdl 13 7 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel


end Erdos883.MidCerts.I50000
