import Erdos883.MidCerts.I25000

/-! Box rows `ib ∈ [0, 7]` of column `ia = 15` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r15_00_0 : boxSegOK I mdl 15 0 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_00_1 : boxSegOK I mdl 15 0 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_00_2 : boxSegOK I mdl 15 0 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 10, true)] = true := by
  decide +kernel

theorem r15_00_3 : boxSegOK I mdl 15 0 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_01_0 : boxSegOK I mdl 15 1 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_01_1 : boxSegOK I mdl 15 1 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_01_2 : boxSegOK I mdl 15 1 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_01_3 : boxSegOK I mdl 15 1 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_02_0 : boxSegOK I mdl 15 2 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_02_1 : boxSegOK I mdl 15 2 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_02_2 : boxSegOK I mdl 15 2 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_02_3 : boxSegOK I mdl 15 2 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_03_0 : boxSegOK I mdl 15 3 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_03_1 : boxSegOK I mdl 15 3 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_03_2 : boxSegOK I mdl 15 3 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_03_3 : boxSegOK I mdl 15 3 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_04_0 : boxSegOK I mdl 15 4 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_04_1 : boxSegOK I mdl 15 4 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_04_2 : boxSegOK I mdl 15 4 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_04_3 : boxSegOK I mdl 15 4 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 5, true)] = true := by
  decide +kernel

theorem r15_05_0 : boxSegOK I mdl 15 5 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_05_1 : boxSegOK I mdl 15 5 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_05_2 : boxSegOK I mdl 15 5 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_05_3 : boxSegOK I mdl 15 5 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r15_06_0 : boxSegOK I mdl 15 6 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_06_1 : boxSegOK I mdl 15 6 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_06_2 : boxSegOK I mdl 15 6 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_06_3 : boxSegOK I mdl 15 6 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r15_07_0 : boxSegOK I mdl 15 7 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_07_1 : boxSegOK I mdl 15 7 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r15_07_2 : boxSegOK I mdl 15 7 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r15_07_3 : boxSegOK I mdl 15 7 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, true), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel


end Erdos883.MidCerts.I25000
