import Erdos883.MidCerts.I10000A18P0

/-! Box rows `ib ∈ [8, 15]` of column `ia = 18` on `[10000, 16000]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r18_08_0 : boxSegOK I mdl 18 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_08_1 : boxSegOK I mdl 18 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_08_2 : boxSegOK I mdl 18 8 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_08_3 : boxSegOK I mdl 18 8 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 0, false), (25, Kind.TU, 11, false), (25, Kind.TU, 11, false)] = true := by
  decide +kernel

theorem r18_09_0 : boxSegOK I mdl 18 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_09_1 : boxSegOK I mdl 18 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_09_2 : boxSegOK I mdl 18 9 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_09_3 : boxSegOK I mdl 18 9 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.TU, 11, false), (25, Kind.TU, 11, false), (25, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r18_10_0 : boxSegOK I mdl 18 10 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_10_1 : boxSegOK I mdl 18 10 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_10_2 : boxSegOK I mdl 18 10 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_10_3 : boxSegOK I mdl 18 10 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.TU, 11, false), (25, Kind.TU, 5, false), (25, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r18_11_0 : boxSegOK I mdl 18 11 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_11_1 : boxSegOK I mdl 18 11 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_11_2 : boxSegOK I mdl 18 11 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_11_3 : boxSegOK I mdl 18 11 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.TU, 5, false), (25, Kind.TU, 5, false), (25, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r18_12_0 : boxSegOK I mdl 18 12 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_12_1 : boxSegOK I mdl 18 12 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_12_2 : boxSegOK I mdl 18 12 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_12_3 : boxSegOK I mdl 18 12 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.TU, 6, false), (25, Kind.TU, 5, false), (25, Kind.TU, 4, false)] = true := by
  decide +kernel

theorem r18_13_0 : boxSegOK I mdl 18 13 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_13_1 : boxSegOK I mdl 18 13 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_13_2 : boxSegOK I mdl 18 13 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_13_3 : boxSegOK I mdl 18 13 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.TU, 4, false), (25, Kind.TU, 3, false)] = true := by
  decide +kernel

theorem r18_14_0 : boxSegOK I mdl 18 14 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_14_1 : boxSegOK I mdl 18 14 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_14_2 : boxSegOK I mdl 18 14 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_14_3 : boxSegOK I mdl 18 14 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.TU, 4, false), (25, Kind.UU, 3, false)] = true := by
  decide +kernel

theorem r18_15_0 : boxSegOK I mdl 18 15 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_15_1 : boxSegOK I mdl 18 15 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_15_2 : boxSegOK I mdl 18 15 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r18_15_3 : boxSegOK I mdl 18 15 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (25, Kind.TU, 5, false), (25, Kind.TU, 5, false)] = true := by
  decide +kernel


end Erdos883.MidCerts.I10000
