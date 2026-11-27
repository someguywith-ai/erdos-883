import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 18`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z18_00 : stripOneZ 18 0 6 6 = true := by
  decide +kernel

theorem z18_01 : stripOneZ 18 1 6 6 = true := by
  decide +kernel

theorem z18_02 : stripOneZ 18 2 6 6 = true := by
  decide +kernel

theorem z18_03 : stripOneZ 18 3 6 6 = true := by
  decide +kernel

theorem z18_04 : stripOneZ 18 4 6 6 = true := by
  decide +kernel

theorem z18_05 : stripOneZ 18 5 6 6 = true := by
  decide +kernel

theorem z18_06 : stripOneZ 18 6 6 6 = true := by
  decide +kernel

theorem z18_07 : stripOneZ 18 7 6 6 = true := by
  decide +kernel

theorem z18_08 : stripOneZ 18 8 6 6 = true := by
  decide +kernel

theorem z18_09 : stripOneZ 18 9 6 6 = true := by
  decide +kernel

theorem z18_10 : stripOneZ 18 10 6 6 = true := by
  decide +kernel

theorem z18_11 : stripOneZ 18 11 6 6 = true := by
  decide +kernel

theorem z18_12 : stripOneZ 18 12 6 6 = true := by
  decide +kernel

theorem z18_13 : stripOneZ 18 13 6 6 = true := by
  decide +kernel

theorem z18_14 : stripOneZ 18 14 6 6 = true := by
  decide +kernel

theorem z18_15 : stripOneZ 18 15 6 6 = true := by
  decide +kernel

theorem z18_16 : stripOneZ 18 16 6 6 = true := by
  decide +kernel

theorem z18_17 : stripOneZ 18 17 6 6 = true := by
  decide +kernel

theorem z18_18 : stripOneZ 18 18 6 6 = true := by
  decide +kernel

theorem z18_19 : stripOneZ 18 19 6 6 = true := by
  decide +kernel

theorem z18_20 : stripOneZ 18 20 6 6 = true := by
  decide +kernel

theorem z18_21 : stripOneZ 18 21 6 6 = true := by
  decide +kernel

theorem z18_22 : stripOneZ 18 22 6 6 = true := by
  decide +kernel

theorem z18_23 : stripOneZ 18 23 6 6 = true := by
  decide +kernel

theorem z18_24 : stripOneZ 18 24 6 6 = true := by
  decide +kernel

theorem z18_25 : stripOneZ 18 25 6 6 = true := by
  decide +kernel

theorem z18_26 : stripOneZ 18 26 6 6 = true := by
  decide +kernel

theorem z18_27 : stripOneZ 18 27 6 6 = true := by
  decide +kernel

theorem z18_28 : stripOneZ 18 28 6 6 = true := by
  decide +kernel

theorem z18_29 : stripOneZ 18 29 6 6 = true := by
  decide +kernel

theorem z18_30 : stripOneZ 18 30 6 6 = true := by
  decide +kernel

theorem z18_31 : stripOneZ 18 31 6 6 = true := by
  decide +kernel

theorem z18_32 : stripOneZ 18 32 6 6 = true := by
  decide +kernel

theorem z18_33 : stripOneZ 18 33 6 6 = true := by
  decide +kernel

theorem z18_34 : stripOneZ 18 34 6 6 = true := by
  decide +kernel

theorem z18_35 : stripOneZ 18 35 6 6 = true := by
  decide +kernel

theorem z18_36 : stripOneZ 18 36 6 6 = true := by
  decide +kernel

theorem z18_37 : stripOneZ 18 37 6 6 = true := by
  decide +kernel

theorem z18_38 : stripOneZ 18 38 6 6 = true := by
  decide +kernel

theorem z18_39 : stripOneZ 18 39 6 6 = true := by
  decide +kernel

theorem z18_40 : stripOneZ 18 40 6 6 = true := by
  decide +kernel

theorem z18_41 : stripOneZ 18 41 6 6 = true := by
  decide +kernel

theorem z18_42 : stripOneZ 18 42 6 6 = true := by
  decide +kernel

theorem z18_43 : stripOneZ 18 43 6 6 = true := by
  decide +kernel

theorem z18_44 : stripOneZ 18 44 6 6 = true := by
  decide +kernel

theorem z18_45 : stripOneZ 18 45 6 6 = true := by
  decide +kernel

theorem z18_46 : stripOneZ 18 46 6 6 = true := by
  decide +kernel

theorem z18_47 : stripOneZ 18 47 6 6 = true := by
  decide +kernel

theorem z18_48 : stripOneZ 18 48 6 6 = true := by
  decide +kernel

theorem z18_49 : stripOneZ 18 49 6 6 = true := by
  decide +kernel

theorem z18_50 : stripOneZ 18 50 6 6 = true := by
  decide +kernel

theorem z18_51 : stripOneZ 18 51 6 6 = true := by
  decide +kernel

theorem z18_52 : stripOneZ 18 52 6 6 = true := by
  decide +kernel

theorem z18_53 : stripOneZ 18 53 6 6 = true := by
  decide +kernel

theorem z18_54 : stripOneZ 18 54 6 6 = true := by
  decide +kernel

theorem len18 : (stripSubs 18).length = 55 := by decide +kernel

theorem passes18 : StripPassesZ 18 := by
  intro i hi
  rw [len18] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z18_00⟩
  | 1, _ => exact ⟨6, 6, z18_01⟩
  | 2, _ => exact ⟨6, 6, z18_02⟩
  | 3, _ => exact ⟨6, 6, z18_03⟩
  | 4, _ => exact ⟨6, 6, z18_04⟩
  | 5, _ => exact ⟨6, 6, z18_05⟩
  | 6, _ => exact ⟨6, 6, z18_06⟩
  | 7, _ => exact ⟨6, 6, z18_07⟩
  | 8, _ => exact ⟨6, 6, z18_08⟩
  | 9, _ => exact ⟨6, 6, z18_09⟩
  | 10, _ => exact ⟨6, 6, z18_10⟩
  | 11, _ => exact ⟨6, 6, z18_11⟩
  | 12, _ => exact ⟨6, 6, z18_12⟩
  | 13, _ => exact ⟨6, 6, z18_13⟩
  | 14, _ => exact ⟨6, 6, z18_14⟩
  | 15, _ => exact ⟨6, 6, z18_15⟩
  | 16, _ => exact ⟨6, 6, z18_16⟩
  | 17, _ => exact ⟨6, 6, z18_17⟩
  | 18, _ => exact ⟨6, 6, z18_18⟩
  | 19, _ => exact ⟨6, 6, z18_19⟩
  | 20, _ => exact ⟨6, 6, z18_20⟩
  | 21, _ => exact ⟨6, 6, z18_21⟩
  | 22, _ => exact ⟨6, 6, z18_22⟩
  | 23, _ => exact ⟨6, 6, z18_23⟩
  | 24, _ => exact ⟨6, 6, z18_24⟩
  | 25, _ => exact ⟨6, 6, z18_25⟩
  | 26, _ => exact ⟨6, 6, z18_26⟩
  | 27, _ => exact ⟨6, 6, z18_27⟩
  | 28, _ => exact ⟨6, 6, z18_28⟩
  | 29, _ => exact ⟨6, 6, z18_29⟩
  | 30, _ => exact ⟨6, 6, z18_30⟩
  | 31, _ => exact ⟨6, 6, z18_31⟩
  | 32, _ => exact ⟨6, 6, z18_32⟩
  | 33, _ => exact ⟨6, 6, z18_33⟩
  | 34, _ => exact ⟨6, 6, z18_34⟩
  | 35, _ => exact ⟨6, 6, z18_35⟩
  | 36, _ => exact ⟨6, 6, z18_36⟩
  | 37, _ => exact ⟨6, 6, z18_37⟩
  | 38, _ => exact ⟨6, 6, z18_38⟩
  | 39, _ => exact ⟨6, 6, z18_39⟩
  | 40, _ => exact ⟨6, 6, z18_40⟩
  | 41, _ => exact ⟨6, 6, z18_41⟩
  | 42, _ => exact ⟨6, 6, z18_42⟩
  | 43, _ => exact ⟨6, 6, z18_43⟩
  | 44, _ => exact ⟨6, 6, z18_44⟩
  | 45, _ => exact ⟨6, 6, z18_45⟩
  | 46, _ => exact ⟨6, 6, z18_46⟩
  | 47, _ => exact ⟨6, 6, z18_47⟩
  | 48, _ => exact ⟨6, 6, z18_48⟩
  | 49, _ => exact ⟨6, 6, z18_49⟩
  | 50, _ => exact ⟨6, 6, z18_50⟩
  | 51, _ => exact ⟨6, 6, z18_51⟩
  | 52, _ => exact ⟨6, 6, z18_52⟩
  | 53, _ => exact ⟨6, 6, z18_53⟩
  | 54, _ => exact ⟨6, 6, z18_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
