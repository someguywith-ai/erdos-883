import Erdos883.MidCerts.I25000A17P0

/-! Box rows `ib ∈ [8, 15]` of column `ia = 17` on `[25000, 33648]` (F1, agents/f1/gen_mid.py).
Hints: the smallest passing cell number `M` and an option, from agents/f1/minM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid Erdos883.Asym Erdos883.Asym.Box

theorem r17_08_0 : boxSegOK I mdl 17 8 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_08_1 : boxSegOK I mdl 17 8 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_08_2 : boxSegOK I mdl 17 8 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_08_3 : boxSegOK I mdl 17 8 15
    [(12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r17_09_0 : boxSegOK I mdl 17 9 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_09_1 : boxSegOK I mdl 17 9 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_09_2 : boxSegOK I mdl 17 9 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_09_3 : boxSegOK I mdl 17 9 15
    [(12, Kind.UU, 12, false), (12, Kind.TU, 11, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r17_10_0 : boxSegOK I mdl 17 10 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_10_1 : boxSegOK I mdl 17 10 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_10_2 : boxSegOK I mdl 17 10 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_10_3 : boxSegOK I mdl 17 10 15
    [(12, Kind.UU, 12, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 5, false)] = true := by
  decide +kernel

theorem r17_11_0 : boxSegOK I mdl 17 11 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_11_1 : boxSegOK I mdl 17 11 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_11_2 : boxSegOK I mdl 17 11 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_11_3 : boxSegOK I mdl 17 11 15
    [(12, Kind.UU, 12, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r17_12_0 : boxSegOK I mdl 17 12 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_12_1 : boxSegOK I mdl 17 12 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_12_2 : boxSegOK I mdl 17 12 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_12_3 : boxSegOK I mdl 17 12 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 7, false)] = true := by
  decide +kernel

theorem r17_13_0 : boxSegOK I mdl 17 13 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_13_1 : boxSegOK I mdl 17 13 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_13_2 : boxSegOK I mdl 17 13 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_13_3 : boxSegOK I mdl 17 13 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r17_14_0 : boxSegOK I mdl 17 14 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_14_1 : boxSegOK I mdl 17 14 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_14_2 : boxSegOK I mdl 17 14 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_14_3 : boxSegOK I mdl 17 14 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 7, false), (12, Kind.TU, 7, false), (12, Kind.TU, 6, false)] = true := by
  decide +kernel

theorem r17_15_0 : boxSegOK I mdl 17 15 0
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_15_1 : boxSegOK I mdl 17 15 5
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_15_2 : boxSegOK I mdl 17 15 10
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.UU, 12, false)] = true := by
  decide +kernel

theorem r17_15_3 : boxSegOK I mdl 17 15 15
    [(12, Kind.UU, 12, false), (12, Kind.UU, 12, false), (12, Kind.TU, 8, false), (12, Kind.TU, 8, false), (12, Kind.TU, 10, false)] = true := by
  decide +kernel


end Erdos883.MidCerts.I25000
