import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 14`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z14_00 : stripOneZ 14 0 6 6 = true := by
  decide +kernel

theorem z14_01 : stripOneZ 14 1 6 6 = true := by
  decide +kernel

theorem z14_02 : stripOneZ 14 2 6 6 = true := by
  decide +kernel

theorem z14_03 : stripOneZ 14 3 6 6 = true := by
  decide +kernel

theorem z14_04 : stripOneZ 14 4 6 6 = true := by
  decide +kernel

theorem z14_05 : stripOneZ 14 5 6 6 = true := by
  decide +kernel

theorem z14_06 : stripOneZ 14 6 6 6 = true := by
  decide +kernel

theorem z14_07 : stripOneZ 14 7 6 6 = true := by
  decide +kernel

theorem z14_08 : stripOneZ 14 8 6 6 = true := by
  decide +kernel

theorem z14_09 : stripOneZ 14 9 6 6 = true := by
  decide +kernel

theorem z14_10 : stripOneZ 14 10 6 6 = true := by
  decide +kernel

theorem z14_11 : stripOneZ 14 11 6 6 = true := by
  decide +kernel

theorem z14_12 : stripOneZ 14 12 6 6 = true := by
  decide +kernel

theorem z14_13 : stripOneZ 14 13 6 6 = true := by
  decide +kernel

theorem z14_14 : stripOneZ 14 14 6 6 = true := by
  decide +kernel

theorem z14_15 : stripOneZ 14 15 6 6 = true := by
  decide +kernel

theorem z14_16 : stripOneZ 14 16 6 6 = true := by
  decide +kernel

theorem z14_17 : stripOneZ 14 17 6 6 = true := by
  decide +kernel

theorem z14_18 : stripOneZ 14 18 6 6 = true := by
  decide +kernel

theorem z14_19 : stripOneZ 14 19 6 6 = true := by
  decide +kernel

theorem z14_20 : stripOneZ 14 20 6 6 = true := by
  decide +kernel

theorem z14_21 : stripOneZ 14 21 6 6 = true := by
  decide +kernel

theorem z14_22 : stripOneZ 14 22 6 6 = true := by
  decide +kernel

theorem z14_23 : stripOneZ 14 23 6 6 = true := by
  decide +kernel

theorem z14_24 : stripOneZ 14 24 6 6 = true := by
  decide +kernel

theorem z14_25 : stripOneZ 14 25 6 6 = true := by
  decide +kernel

theorem z14_26 : stripOneZ 14 26 6 6 = true := by
  decide +kernel

theorem z14_27 : stripOneZ 14 27 6 6 = true := by
  decide +kernel

theorem z14_28 : stripOneZ 14 28 6 6 = true := by
  decide +kernel

theorem z14_29 : stripOneZ 14 29 6 6 = true := by
  decide +kernel

theorem z14_30 : stripOneZ 14 30 6 6 = true := by
  decide +kernel

theorem z14_31 : stripOneZ 14 31 6 6 = true := by
  decide +kernel

theorem z14_32 : stripOneZ 14 32 6 6 = true := by
  decide +kernel

theorem z14_33 : stripOneZ 14 33 6 6 = true := by
  decide +kernel

theorem z14_34 : stripOneZ 14 34 6 6 = true := by
  decide +kernel

theorem z14_35 : stripOneZ 14 35 6 6 = true := by
  decide +kernel

theorem z14_36 : stripOneZ 14 36 6 6 = true := by
  decide +kernel

theorem z14_37 : stripOneZ 14 37 6 6 = true := by
  decide +kernel

theorem z14_38 : stripOneZ 14 38 6 6 = true := by
  decide +kernel

theorem z14_39 : stripOneZ 14 39 6 6 = true := by
  decide +kernel

theorem z14_40 : stripOneZ 14 40 6 6 = true := by
  decide +kernel

theorem z14_41 : stripOneZ 14 41 6 6 = true := by
  decide +kernel

theorem z14_42 : stripOneZ 14 42 6 6 = true := by
  decide +kernel

theorem z14_43 : stripOneZ 14 43 6 6 = true := by
  decide +kernel

theorem z14_44 : stripOneZ 14 44 6 6 = true := by
  decide +kernel

theorem z14_45 : stripOneZ 14 45 6 6 = true := by
  decide +kernel

theorem z14_46 : stripOneZ 14 46 6 6 = true := by
  decide +kernel

theorem z14_47 : stripOneZ 14 47 6 6 = true := by
  decide +kernel

theorem z14_48 : stripOneZ 14 48 6 6 = true := by
  decide +kernel

theorem z14_49 : stripOneZ 14 49 6 6 = true := by
  decide +kernel

theorem z14_50 : stripOneZ 14 50 6 6 = true := by
  decide +kernel

theorem z14_51 : stripOneZ 14 51 6 6 = true := by
  decide +kernel

theorem z14_52 : stripOneZ 14 52 6 6 = true := by
  decide +kernel

theorem z14_53 : stripOneZ 14 53 6 6 = true := by
  decide +kernel

theorem z14_54 : stripOneZ 14 54 6 6 = true := by
  decide +kernel

theorem len14 : (stripSubs 14).length = 55 := by decide +kernel

theorem passes14 : StripPassesZ 14 := by
  intro i hi
  rw [len14] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z14_00⟩
  | 1, _ => exact ⟨6, 6, z14_01⟩
  | 2, _ => exact ⟨6, 6, z14_02⟩
  | 3, _ => exact ⟨6, 6, z14_03⟩
  | 4, _ => exact ⟨6, 6, z14_04⟩
  | 5, _ => exact ⟨6, 6, z14_05⟩
  | 6, _ => exact ⟨6, 6, z14_06⟩
  | 7, _ => exact ⟨6, 6, z14_07⟩
  | 8, _ => exact ⟨6, 6, z14_08⟩
  | 9, _ => exact ⟨6, 6, z14_09⟩
  | 10, _ => exact ⟨6, 6, z14_10⟩
  | 11, _ => exact ⟨6, 6, z14_11⟩
  | 12, _ => exact ⟨6, 6, z14_12⟩
  | 13, _ => exact ⟨6, 6, z14_13⟩
  | 14, _ => exact ⟨6, 6, z14_14⟩
  | 15, _ => exact ⟨6, 6, z14_15⟩
  | 16, _ => exact ⟨6, 6, z14_16⟩
  | 17, _ => exact ⟨6, 6, z14_17⟩
  | 18, _ => exact ⟨6, 6, z14_18⟩
  | 19, _ => exact ⟨6, 6, z14_19⟩
  | 20, _ => exact ⟨6, 6, z14_20⟩
  | 21, _ => exact ⟨6, 6, z14_21⟩
  | 22, _ => exact ⟨6, 6, z14_22⟩
  | 23, _ => exact ⟨6, 6, z14_23⟩
  | 24, _ => exact ⟨6, 6, z14_24⟩
  | 25, _ => exact ⟨6, 6, z14_25⟩
  | 26, _ => exact ⟨6, 6, z14_26⟩
  | 27, _ => exact ⟨6, 6, z14_27⟩
  | 28, _ => exact ⟨6, 6, z14_28⟩
  | 29, _ => exact ⟨6, 6, z14_29⟩
  | 30, _ => exact ⟨6, 6, z14_30⟩
  | 31, _ => exact ⟨6, 6, z14_31⟩
  | 32, _ => exact ⟨6, 6, z14_32⟩
  | 33, _ => exact ⟨6, 6, z14_33⟩
  | 34, _ => exact ⟨6, 6, z14_34⟩
  | 35, _ => exact ⟨6, 6, z14_35⟩
  | 36, _ => exact ⟨6, 6, z14_36⟩
  | 37, _ => exact ⟨6, 6, z14_37⟩
  | 38, _ => exact ⟨6, 6, z14_38⟩
  | 39, _ => exact ⟨6, 6, z14_39⟩
  | 40, _ => exact ⟨6, 6, z14_40⟩
  | 41, _ => exact ⟨6, 6, z14_41⟩
  | 42, _ => exact ⟨6, 6, z14_42⟩
  | 43, _ => exact ⟨6, 6, z14_43⟩
  | 44, _ => exact ⟨6, 6, z14_44⟩
  | 45, _ => exact ⟨6, 6, z14_45⟩
  | 46, _ => exact ⟨6, 6, z14_46⟩
  | 47, _ => exact ⟨6, 6, z14_47⟩
  | 48, _ => exact ⟨6, 6, z14_48⟩
  | 49, _ => exact ⟨6, 6, z14_49⟩
  | 50, _ => exact ⟨6, 6, z14_50⟩
  | 51, _ => exact ⟨6, 6, z14_51⟩
  | 52, _ => exact ⟨6, 6, z14_52⟩
  | 53, _ => exact ⟨6, 6, z14_53⟩
  | 54, _ => exact ⟨6, 6, z14_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
