import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 9`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z09_00 : stripOneZ 9 0 6 6 = true := by
  decide +kernel

theorem z09_01 : stripOneZ 9 1 6 6 = true := by
  decide +kernel

theorem z09_02 : stripOneZ 9 2 6 6 = true := by
  decide +kernel

theorem z09_03 : stripOneZ 9 3 6 6 = true := by
  decide +kernel

theorem z09_04 : stripOneZ 9 4 6 6 = true := by
  decide +kernel

theorem z09_05 : stripOneZ 9 5 6 6 = true := by
  decide +kernel

theorem z09_06 : stripOneZ 9 6 6 6 = true := by
  decide +kernel

theorem z09_07 : stripOneZ 9 7 6 6 = true := by
  decide +kernel

theorem z09_08 : stripOneZ 9 8 6 6 = true := by
  decide +kernel

theorem z09_09 : stripOneZ 9 9 6 6 = true := by
  decide +kernel

theorem z09_10 : stripOneZ 9 10 6 6 = true := by
  decide +kernel

theorem z09_11 : stripOneZ 9 11 6 6 = true := by
  decide +kernel

theorem z09_12 : stripOneZ 9 12 6 6 = true := by
  decide +kernel

theorem z09_13 : stripOneZ 9 13 6 6 = true := by
  decide +kernel

theorem z09_14 : stripOneZ 9 14 6 6 = true := by
  decide +kernel

theorem z09_15 : stripOneZ 9 15 6 6 = true := by
  decide +kernel

theorem z09_16 : stripOneZ 9 16 6 6 = true := by
  decide +kernel

theorem z09_17 : stripOneZ 9 17 6 6 = true := by
  decide +kernel

theorem z09_18 : stripOneZ 9 18 6 6 = true := by
  decide +kernel

theorem z09_19 : stripOneZ 9 19 6 6 = true := by
  decide +kernel

theorem z09_20 : stripOneZ 9 20 6 6 = true := by
  decide +kernel

theorem z09_21 : stripOneZ 9 21 6 6 = true := by
  decide +kernel

theorem z09_22 : stripOneZ 9 22 6 6 = true := by
  decide +kernel

theorem z09_23 : stripOneZ 9 23 6 6 = true := by
  decide +kernel

theorem z09_24 : stripOneZ 9 24 6 6 = true := by
  decide +kernel

theorem z09_25 : stripOneZ 9 25 6 6 = true := by
  decide +kernel

theorem z09_26 : stripOneZ 9 26 6 6 = true := by
  decide +kernel

theorem z09_27 : stripOneZ 9 27 6 6 = true := by
  decide +kernel

theorem z09_28 : stripOneZ 9 28 6 6 = true := by
  decide +kernel

theorem z09_29 : stripOneZ 9 29 6 6 = true := by
  decide +kernel

theorem z09_30 : stripOneZ 9 30 6 6 = true := by
  decide +kernel

theorem z09_31 : stripOneZ 9 31 6 6 = true := by
  decide +kernel

theorem z09_32 : stripOneZ 9 32 6 6 = true := by
  decide +kernel

theorem z09_33 : stripOneZ 9 33 6 6 = true := by
  decide +kernel

theorem z09_34 : stripOneZ 9 34 6 6 = true := by
  decide +kernel

theorem z09_35 : stripOneZ 9 35 6 6 = true := by
  decide +kernel

theorem z09_36 : stripOneZ 9 36 6 6 = true := by
  decide +kernel

theorem z09_37 : stripOneZ 9 37 6 6 = true := by
  decide +kernel

theorem z09_38 : stripOneZ 9 38 6 6 = true := by
  decide +kernel

theorem z09_39 : stripOneZ 9 39 6 6 = true := by
  decide +kernel

theorem z09_40 : stripOneZ 9 40 6 6 = true := by
  decide +kernel

theorem z09_41 : stripOneZ 9 41 6 6 = true := by
  decide +kernel

theorem z09_42 : stripOneZ 9 42 6 6 = true := by
  decide +kernel

theorem z09_43 : stripOneZ 9 43 6 6 = true := by
  decide +kernel

theorem z09_44 : stripOneZ 9 44 6 6 = true := by
  decide +kernel

theorem z09_45 : stripOneZ 9 45 6 6 = true := by
  decide +kernel

theorem z09_46 : stripOneZ 9 46 6 6 = true := by
  decide +kernel

theorem z09_47 : stripOneZ 9 47 6 6 = true := by
  decide +kernel

theorem z09_48 : stripOneZ 9 48 6 6 = true := by
  decide +kernel

theorem z09_49 : stripOneZ 9 49 6 6 = true := by
  decide +kernel

theorem z09_50 : stripOneZ 9 50 6 6 = true := by
  decide +kernel

theorem z09_51 : stripOneZ 9 51 6 6 = true := by
  decide +kernel

theorem z09_52 : stripOneZ 9 52 6 6 = true := by
  decide +kernel

theorem z09_53 : stripOneZ 9 53 6 6 = true := by
  decide +kernel

theorem z09_54 : stripOneZ 9 54 6 6 = true := by
  decide +kernel

theorem len09 : (stripSubs 9).length = 55 := by decide +kernel

theorem passes09 : StripPassesZ 9 := by
  intro i hi
  rw [len09] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z09_00⟩
  | 1, _ => exact ⟨6, 6, z09_01⟩
  | 2, _ => exact ⟨6, 6, z09_02⟩
  | 3, _ => exact ⟨6, 6, z09_03⟩
  | 4, _ => exact ⟨6, 6, z09_04⟩
  | 5, _ => exact ⟨6, 6, z09_05⟩
  | 6, _ => exact ⟨6, 6, z09_06⟩
  | 7, _ => exact ⟨6, 6, z09_07⟩
  | 8, _ => exact ⟨6, 6, z09_08⟩
  | 9, _ => exact ⟨6, 6, z09_09⟩
  | 10, _ => exact ⟨6, 6, z09_10⟩
  | 11, _ => exact ⟨6, 6, z09_11⟩
  | 12, _ => exact ⟨6, 6, z09_12⟩
  | 13, _ => exact ⟨6, 6, z09_13⟩
  | 14, _ => exact ⟨6, 6, z09_14⟩
  | 15, _ => exact ⟨6, 6, z09_15⟩
  | 16, _ => exact ⟨6, 6, z09_16⟩
  | 17, _ => exact ⟨6, 6, z09_17⟩
  | 18, _ => exact ⟨6, 6, z09_18⟩
  | 19, _ => exact ⟨6, 6, z09_19⟩
  | 20, _ => exact ⟨6, 6, z09_20⟩
  | 21, _ => exact ⟨6, 6, z09_21⟩
  | 22, _ => exact ⟨6, 6, z09_22⟩
  | 23, _ => exact ⟨6, 6, z09_23⟩
  | 24, _ => exact ⟨6, 6, z09_24⟩
  | 25, _ => exact ⟨6, 6, z09_25⟩
  | 26, _ => exact ⟨6, 6, z09_26⟩
  | 27, _ => exact ⟨6, 6, z09_27⟩
  | 28, _ => exact ⟨6, 6, z09_28⟩
  | 29, _ => exact ⟨6, 6, z09_29⟩
  | 30, _ => exact ⟨6, 6, z09_30⟩
  | 31, _ => exact ⟨6, 6, z09_31⟩
  | 32, _ => exact ⟨6, 6, z09_32⟩
  | 33, _ => exact ⟨6, 6, z09_33⟩
  | 34, _ => exact ⟨6, 6, z09_34⟩
  | 35, _ => exact ⟨6, 6, z09_35⟩
  | 36, _ => exact ⟨6, 6, z09_36⟩
  | 37, _ => exact ⟨6, 6, z09_37⟩
  | 38, _ => exact ⟨6, 6, z09_38⟩
  | 39, _ => exact ⟨6, 6, z09_39⟩
  | 40, _ => exact ⟨6, 6, z09_40⟩
  | 41, _ => exact ⟨6, 6, z09_41⟩
  | 42, _ => exact ⟨6, 6, z09_42⟩
  | 43, _ => exact ⟨6, 6, z09_43⟩
  | 44, _ => exact ⟨6, 6, z09_44⟩
  | 45, _ => exact ⟨6, 6, z09_45⟩
  | 46, _ => exact ⟨6, 6, z09_46⟩
  | 47, _ => exact ⟨6, 6, z09_47⟩
  | 48, _ => exact ⟨6, 6, z09_48⟩
  | 49, _ => exact ⟨6, 6, z09_49⟩
  | 50, _ => exact ⟨6, 6, z09_50⟩
  | 51, _ => exact ⟨6, 6, z09_51⟩
  | 52, _ => exact ⟨6, 6, z09_52⟩
  | 53, _ => exact ⟨6, 6, z09_53⟩
  | 54, _ => exact ⟨6, 6, z09_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
