import Erdos883.MidCerts.I50000

/-! Box rows `ib ∈ [0, 7]` of column `ia = 11` on `[50000, 81578]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r11_00_0 : boxSegOK I mdl 11 0 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_00_1 : boxSegOK I mdl 11 0 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_00_2 : boxSegOK I mdl 11 0 10
    [(12, Kind.TU, 5, true), (12, Kind.TU, 8, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r11_00_3 : boxSegOK I mdl 11 0 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r11_01_0 : boxSegOK I mdl 11 1 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_01_1 : boxSegOK I mdl 11 1 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_01_2 : boxSegOK I mdl 11 1 10
    [(12, Kind.TU, 6, true), (12, Kind.TU, 11, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r11_01_3 : boxSegOK I mdl 11 1 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r11_02_0 : boxSegOK I mdl 11 2 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_02_1 : boxSegOK I mdl 11 2 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_02_2 : boxSegOK I mdl 11 2 10
    [(12, Kind.TU, 8, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r11_02_3 : boxSegOK I mdl 11 2 15
    [(12, Kind.TU, 11, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r11_03_0 : boxSegOK I mdl 11 3 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_03_1 : boxSegOK I mdl 11 3 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_03_2 : boxSegOK I mdl 11 3 10
    [(12, Kind.TU, 11, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r11_03_3 : boxSegOK I mdl 11 3 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r11_04_0 : boxSegOK I mdl 11 4 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_04_1 : boxSegOK I mdl 11 4 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_04_2 : boxSegOK I mdl 11 4 10
    [(12, Kind.TU, 11, true), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r11_04_3 : boxSegOK I mdl 11 4 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r11_05_0 : boxSegOK I mdl 11 5 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_05_1 : boxSegOK I mdl 11 5 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_05_2 : boxSegOK I mdl 11 5 10
    [(12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r11_05_3 : boxSegOK I mdl 11 5 15
    [(12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r11_06_0 : boxSegOK I mdl 11 6 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_06_1 : boxSegOK I mdl 11 6 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_06_2 : boxSegOK I mdl 11 6 10
    [(12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r11_06_3 : boxSegOK I mdl 11 6 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r11_07_0 : boxSegOK I mdl 11 7 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_07_1 : boxSegOK I mdl 11 7 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r11_07_2 : boxSegOK I mdl 11 7 10
    [(12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false)] = true := by
  decide +kernel

theorem r11_07_3 : boxSegOK I mdl 11 7 15
    [(12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel


end Erdos883.MidCerts.I50000
