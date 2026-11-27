import Erdos883.MidCerts.I25000

/-! Box rows `ib ∈ [0, 7]` of column `ia = 14` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r14_00_0 : boxSegOK I mdl 14 0 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_00_1 : boxSegOK I mdl 14 0 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_00_2 : boxSegOK I mdl 14 0 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, true), (12, Kind.TU, 10, false)] = true := by
  decide +kernel

theorem r14_00_3 : boxSegOK I mdl 14 0 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_01_0 : boxSegOK I mdl 14 1 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_01_1 : boxSegOK I mdl 14 1 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_01_2 : boxSegOK I mdl 14 1 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 9, true), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_01_3 : boxSegOK I mdl 14 1 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_02_0 : boxSegOK I mdl 14 2 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_02_1 : boxSegOK I mdl 14 2 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_02_2 : boxSegOK I mdl 14 2 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 10, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_02_3 : boxSegOK I mdl 14 2 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_03_0 : boxSegOK I mdl 14 3 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_03_1 : boxSegOK I mdl 14 3 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_03_2 : boxSegOK I mdl 14 3 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_03_3 : boxSegOK I mdl 14 3 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_04_0 : boxSegOK I mdl 14 4 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_04_1 : boxSegOK I mdl 14 4 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_04_2 : boxSegOK I mdl 14 4 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_04_3 : boxSegOK I mdl 14 4 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r14_05_0 : boxSegOK I mdl 14 5 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_05_1 : boxSegOK I mdl 14 5 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_05_2 : boxSegOK I mdl 14 5 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_05_3 : boxSegOK I mdl 14 5 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r14_06_0 : boxSegOK I mdl 14 6 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_06_1 : boxSegOK I mdl 14 6 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_06_2 : boxSegOK I mdl 14 6 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_06_3 : boxSegOK I mdl 14 6 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r14_07_0 : boxSegOK I mdl 14 7 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_07_1 : boxSegOK I mdl 14 7 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r14_07_2 : boxSegOK I mdl 14 7 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r14_07_3 : boxSegOK I mdl 14 7 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel


end Erdos883.MidCerts.I25000
