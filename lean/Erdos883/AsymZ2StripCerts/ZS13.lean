import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 13`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z13_00 : stripOneZ 13 0 6 6 = true := by
  decide +kernel

theorem z13_01 : stripOneZ 13 1 6 6 = true := by
  decide +kernel

theorem z13_02 : stripOneZ 13 2 6 6 = true := by
  decide +kernel

theorem z13_03 : stripOneZ 13 3 6 6 = true := by
  decide +kernel

theorem z13_04 : stripOneZ 13 4 6 6 = true := by
  decide +kernel

theorem z13_05 : stripOneZ 13 5 6 6 = true := by
  decide +kernel

theorem z13_06 : stripOneZ 13 6 6 6 = true := by
  decide +kernel

theorem z13_07 : stripOneZ 13 7 6 6 = true := by
  decide +kernel

theorem z13_08 : stripOneZ 13 8 6 6 = true := by
  decide +kernel

theorem z13_09 : stripOneZ 13 9 6 6 = true := by
  decide +kernel

theorem z13_10 : stripOneZ 13 10 6 6 = true := by
  decide +kernel

theorem z13_11 : stripOneZ 13 11 6 6 = true := by
  decide +kernel

theorem z13_12 : stripOneZ 13 12 6 6 = true := by
  decide +kernel

theorem z13_13 : stripOneZ 13 13 6 6 = true := by
  decide +kernel

theorem z13_14 : stripOneZ 13 14 6 6 = true := by
  decide +kernel

theorem z13_15 : stripOneZ 13 15 6 6 = true := by
  decide +kernel

theorem z13_16 : stripOneZ 13 16 6 6 = true := by
  decide +kernel

theorem z13_17 : stripOneZ 13 17 6 6 = true := by
  decide +kernel

theorem z13_18 : stripOneZ 13 18 6 6 = true := by
  decide +kernel

theorem z13_19 : stripOneZ 13 19 6 6 = true := by
  decide +kernel

theorem z13_20 : stripOneZ 13 20 6 6 = true := by
  decide +kernel

theorem z13_21 : stripOneZ 13 21 6 6 = true := by
  decide +kernel

theorem z13_22 : stripOneZ 13 22 6 6 = true := by
  decide +kernel

theorem z13_23 : stripOneZ 13 23 6 6 = true := by
  decide +kernel

theorem z13_24 : stripOneZ 13 24 6 6 = true := by
  decide +kernel

theorem z13_25 : stripOneZ 13 25 6 6 = true := by
  decide +kernel

theorem z13_26 : stripOneZ 13 26 6 6 = true := by
  decide +kernel

theorem z13_27 : stripOneZ 13 27 6 6 = true := by
  decide +kernel

theorem z13_28 : stripOneZ 13 28 6 6 = true := by
  decide +kernel

theorem z13_29 : stripOneZ 13 29 6 6 = true := by
  decide +kernel

theorem z13_30 : stripOneZ 13 30 6 6 = true := by
  decide +kernel

theorem z13_31 : stripOneZ 13 31 6 6 = true := by
  decide +kernel

theorem z13_32 : stripOneZ 13 32 6 6 = true := by
  decide +kernel

theorem z13_33 : stripOneZ 13 33 6 6 = true := by
  decide +kernel

theorem z13_34 : stripOneZ 13 34 6 6 = true := by
  decide +kernel

theorem z13_35 : stripOneZ 13 35 6 6 = true := by
  decide +kernel

theorem z13_36 : stripOneZ 13 36 6 6 = true := by
  decide +kernel

theorem z13_37 : stripOneZ 13 37 6 6 = true := by
  decide +kernel

theorem z13_38 : stripOneZ 13 38 6 6 = true := by
  decide +kernel

theorem z13_39 : stripOneZ 13 39 6 6 = true := by
  decide +kernel

theorem z13_40 : stripOneZ 13 40 6 6 = true := by
  decide +kernel

theorem z13_41 : stripOneZ 13 41 6 6 = true := by
  decide +kernel

theorem z13_42 : stripOneZ 13 42 6 6 = true := by
  decide +kernel

theorem z13_43 : stripOneZ 13 43 6 6 = true := by
  decide +kernel

theorem z13_44 : stripOneZ 13 44 6 6 = true := by
  decide +kernel

theorem z13_45 : stripOneZ 13 45 6 6 = true := by
  decide +kernel

theorem z13_46 : stripOneZ 13 46 6 6 = true := by
  decide +kernel

theorem z13_47 : stripOneZ 13 47 6 6 = true := by
  decide +kernel

theorem z13_48 : stripOneZ 13 48 6 6 = true := by
  decide +kernel

theorem z13_49 : stripOneZ 13 49 6 6 = true := by
  decide +kernel

theorem z13_50 : stripOneZ 13 50 6 6 = true := by
  decide +kernel

theorem z13_51 : stripOneZ 13 51 6 6 = true := by
  decide +kernel

theorem z13_52 : stripOneZ 13 52 6 6 = true := by
  decide +kernel

theorem z13_53 : stripOneZ 13 53 6 6 = true := by
  decide +kernel

theorem z13_54 : stripOneZ 13 54 6 6 = true := by
  decide +kernel

theorem len13 : (stripSubs 13).length = 55 := by decide +kernel

theorem passes13 : StripPassesZ 13 := by
  intro i hi
  rw [len13] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z13_00⟩
  | 1, _ => exact ⟨6, 6, z13_01⟩
  | 2, _ => exact ⟨6, 6, z13_02⟩
  | 3, _ => exact ⟨6, 6, z13_03⟩
  | 4, _ => exact ⟨6, 6, z13_04⟩
  | 5, _ => exact ⟨6, 6, z13_05⟩
  | 6, _ => exact ⟨6, 6, z13_06⟩
  | 7, _ => exact ⟨6, 6, z13_07⟩
  | 8, _ => exact ⟨6, 6, z13_08⟩
  | 9, _ => exact ⟨6, 6, z13_09⟩
  | 10, _ => exact ⟨6, 6, z13_10⟩
  | 11, _ => exact ⟨6, 6, z13_11⟩
  | 12, _ => exact ⟨6, 6, z13_12⟩
  | 13, _ => exact ⟨6, 6, z13_13⟩
  | 14, _ => exact ⟨6, 6, z13_14⟩
  | 15, _ => exact ⟨6, 6, z13_15⟩
  | 16, _ => exact ⟨6, 6, z13_16⟩
  | 17, _ => exact ⟨6, 6, z13_17⟩
  | 18, _ => exact ⟨6, 6, z13_18⟩
  | 19, _ => exact ⟨6, 6, z13_19⟩
  | 20, _ => exact ⟨6, 6, z13_20⟩
  | 21, _ => exact ⟨6, 6, z13_21⟩
  | 22, _ => exact ⟨6, 6, z13_22⟩
  | 23, _ => exact ⟨6, 6, z13_23⟩
  | 24, _ => exact ⟨6, 6, z13_24⟩
  | 25, _ => exact ⟨6, 6, z13_25⟩
  | 26, _ => exact ⟨6, 6, z13_26⟩
  | 27, _ => exact ⟨6, 6, z13_27⟩
  | 28, _ => exact ⟨6, 6, z13_28⟩
  | 29, _ => exact ⟨6, 6, z13_29⟩
  | 30, _ => exact ⟨6, 6, z13_30⟩
  | 31, _ => exact ⟨6, 6, z13_31⟩
  | 32, _ => exact ⟨6, 6, z13_32⟩
  | 33, _ => exact ⟨6, 6, z13_33⟩
  | 34, _ => exact ⟨6, 6, z13_34⟩
  | 35, _ => exact ⟨6, 6, z13_35⟩
  | 36, _ => exact ⟨6, 6, z13_36⟩
  | 37, _ => exact ⟨6, 6, z13_37⟩
  | 38, _ => exact ⟨6, 6, z13_38⟩
  | 39, _ => exact ⟨6, 6, z13_39⟩
  | 40, _ => exact ⟨6, 6, z13_40⟩
  | 41, _ => exact ⟨6, 6, z13_41⟩
  | 42, _ => exact ⟨6, 6, z13_42⟩
  | 43, _ => exact ⟨6, 6, z13_43⟩
  | 44, _ => exact ⟨6, 6, z13_44⟩
  | 45, _ => exact ⟨6, 6, z13_45⟩
  | 46, _ => exact ⟨6, 6, z13_46⟩
  | 47, _ => exact ⟨6, 6, z13_47⟩
  | 48, _ => exact ⟨6, 6, z13_48⟩
  | 49, _ => exact ⟨6, 6, z13_49⟩
  | 50, _ => exact ⟨6, 6, z13_50⟩
  | 51, _ => exact ⟨6, 6, z13_51⟩
  | 52, _ => exact ⟨6, 6, z13_52⟩
  | 53, _ => exact ⟨6, 6, z13_53⟩
  | 54, _ => exact ⟨6, 6, z13_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
