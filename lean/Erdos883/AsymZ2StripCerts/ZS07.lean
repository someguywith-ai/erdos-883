import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 7`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z07_00 : stripOneZ 7 0 6 6 = true := by
  decide +kernel

theorem z07_01 : stripOneZ 7 1 6 6 = true := by
  decide +kernel

theorem z07_02 : stripOneZ 7 2 6 6 = true := by
  decide +kernel

theorem z07_03 : stripOneZ 7 3 6 6 = true := by
  decide +kernel

theorem z07_04 : stripOneZ 7 4 6 6 = true := by
  decide +kernel

theorem z07_05 : stripOneZ 7 5 6 6 = true := by
  decide +kernel

theorem z07_06 : stripOneZ 7 6 6 6 = true := by
  decide +kernel

theorem z07_07 : stripOneZ 7 7 6 6 = true := by
  decide +kernel

theorem z07_08 : stripOneZ 7 8 6 6 = true := by
  decide +kernel

theorem z07_09 : stripOneZ 7 9 6 6 = true := by
  decide +kernel

theorem z07_10 : stripOneZ 7 10 6 6 = true := by
  decide +kernel

theorem z07_11 : stripOneZ 7 11 6 6 = true := by
  decide +kernel

theorem z07_12 : stripOneZ 7 12 6 6 = true := by
  decide +kernel

theorem z07_13 : stripOneZ 7 13 6 6 = true := by
  decide +kernel

theorem z07_14 : stripOneZ 7 14 6 6 = true := by
  decide +kernel

theorem z07_15 : stripOneZ 7 15 6 6 = true := by
  decide +kernel

theorem z07_16 : stripOneZ 7 16 6 6 = true := by
  decide +kernel

theorem z07_17 : stripOneZ 7 17 6 6 = true := by
  decide +kernel

theorem z07_18 : stripOneZ 7 18 6 6 = true := by
  decide +kernel

theorem z07_19 : stripOneZ 7 19 6 6 = true := by
  decide +kernel

theorem z07_20 : stripOneZ 7 20 6 6 = true := by
  decide +kernel

theorem z07_21 : stripOneZ 7 21 6 6 = true := by
  decide +kernel

theorem z07_22 : stripOneZ 7 22 6 6 = true := by
  decide +kernel

theorem z07_23 : stripOneZ 7 23 6 6 = true := by
  decide +kernel

theorem z07_24 : stripOneZ 7 24 6 6 = true := by
  decide +kernel

theorem z07_25 : stripOneZ 7 25 6 6 = true := by
  decide +kernel

theorem z07_26 : stripOneZ 7 26 6 6 = true := by
  decide +kernel

theorem z07_27 : stripOneZ 7 27 6 6 = true := by
  decide +kernel

theorem z07_28 : stripOneZ 7 28 6 6 = true := by
  decide +kernel

theorem z07_29 : stripOneZ 7 29 6 6 = true := by
  decide +kernel

theorem z07_30 : stripOneZ 7 30 6 6 = true := by
  decide +kernel

theorem z07_31 : stripOneZ 7 31 6 6 = true := by
  decide +kernel

theorem z07_32 : stripOneZ 7 32 6 6 = true := by
  decide +kernel

theorem z07_33 : stripOneZ 7 33 6 6 = true := by
  decide +kernel

theorem z07_34 : stripOneZ 7 34 6 6 = true := by
  decide +kernel

theorem z07_35 : stripOneZ 7 35 6 6 = true := by
  decide +kernel

theorem z07_36 : stripOneZ 7 36 6 6 = true := by
  decide +kernel

theorem z07_37 : stripOneZ 7 37 6 6 = true := by
  decide +kernel

theorem z07_38 : stripOneZ 7 38 6 6 = true := by
  decide +kernel

theorem z07_39 : stripOneZ 7 39 6 6 = true := by
  decide +kernel

theorem z07_40 : stripOneZ 7 40 6 6 = true := by
  decide +kernel

theorem z07_41 : stripOneZ 7 41 6 6 = true := by
  decide +kernel

theorem z07_42 : stripOneZ 7 42 6 6 = true := by
  decide +kernel

theorem z07_43 : stripOneZ 7 43 6 6 = true := by
  decide +kernel

theorem z07_44 : stripOneZ 7 44 6 6 = true := by
  decide +kernel

theorem z07_45 : stripOneZ 7 45 6 6 = true := by
  decide +kernel

theorem z07_46 : stripOneZ 7 46 6 6 = true := by
  decide +kernel

theorem z07_47 : stripOneZ 7 47 6 6 = true := by
  decide +kernel

theorem z07_48 : stripOneZ 7 48 6 6 = true := by
  decide +kernel

theorem z07_49 : stripOneZ 7 49 6 6 = true := by
  decide +kernel

theorem z07_50 : stripOneZ 7 50 6 6 = true := by
  decide +kernel

theorem z07_51 : stripOneZ 7 51 6 6 = true := by
  decide +kernel

theorem z07_52 : stripOneZ 7 52 6 6 = true := by
  decide +kernel

theorem z07_53 : stripOneZ 7 53 6 6 = true := by
  decide +kernel

theorem z07_54 : stripOneZ 7 54 6 6 = true := by
  decide +kernel

theorem len07 : (stripSubs 7).length = 55 := by decide +kernel

theorem passes07 : StripPassesZ 7 := by
  intro i hi
  rw [len07] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z07_00⟩
  | 1, _ => exact ⟨6, 6, z07_01⟩
  | 2, _ => exact ⟨6, 6, z07_02⟩
  | 3, _ => exact ⟨6, 6, z07_03⟩
  | 4, _ => exact ⟨6, 6, z07_04⟩
  | 5, _ => exact ⟨6, 6, z07_05⟩
  | 6, _ => exact ⟨6, 6, z07_06⟩
  | 7, _ => exact ⟨6, 6, z07_07⟩
  | 8, _ => exact ⟨6, 6, z07_08⟩
  | 9, _ => exact ⟨6, 6, z07_09⟩
  | 10, _ => exact ⟨6, 6, z07_10⟩
  | 11, _ => exact ⟨6, 6, z07_11⟩
  | 12, _ => exact ⟨6, 6, z07_12⟩
  | 13, _ => exact ⟨6, 6, z07_13⟩
  | 14, _ => exact ⟨6, 6, z07_14⟩
  | 15, _ => exact ⟨6, 6, z07_15⟩
  | 16, _ => exact ⟨6, 6, z07_16⟩
  | 17, _ => exact ⟨6, 6, z07_17⟩
  | 18, _ => exact ⟨6, 6, z07_18⟩
  | 19, _ => exact ⟨6, 6, z07_19⟩
  | 20, _ => exact ⟨6, 6, z07_20⟩
  | 21, _ => exact ⟨6, 6, z07_21⟩
  | 22, _ => exact ⟨6, 6, z07_22⟩
  | 23, _ => exact ⟨6, 6, z07_23⟩
  | 24, _ => exact ⟨6, 6, z07_24⟩
  | 25, _ => exact ⟨6, 6, z07_25⟩
  | 26, _ => exact ⟨6, 6, z07_26⟩
  | 27, _ => exact ⟨6, 6, z07_27⟩
  | 28, _ => exact ⟨6, 6, z07_28⟩
  | 29, _ => exact ⟨6, 6, z07_29⟩
  | 30, _ => exact ⟨6, 6, z07_30⟩
  | 31, _ => exact ⟨6, 6, z07_31⟩
  | 32, _ => exact ⟨6, 6, z07_32⟩
  | 33, _ => exact ⟨6, 6, z07_33⟩
  | 34, _ => exact ⟨6, 6, z07_34⟩
  | 35, _ => exact ⟨6, 6, z07_35⟩
  | 36, _ => exact ⟨6, 6, z07_36⟩
  | 37, _ => exact ⟨6, 6, z07_37⟩
  | 38, _ => exact ⟨6, 6, z07_38⟩
  | 39, _ => exact ⟨6, 6, z07_39⟩
  | 40, _ => exact ⟨6, 6, z07_40⟩
  | 41, _ => exact ⟨6, 6, z07_41⟩
  | 42, _ => exact ⟨6, 6, z07_42⟩
  | 43, _ => exact ⟨6, 6, z07_43⟩
  | 44, _ => exact ⟨6, 6, z07_44⟩
  | 45, _ => exact ⟨6, 6, z07_45⟩
  | 46, _ => exact ⟨6, 6, z07_46⟩
  | 47, _ => exact ⟨6, 6, z07_47⟩
  | 48, _ => exact ⟨6, 6, z07_48⟩
  | 49, _ => exact ⟨6, 6, z07_49⟩
  | 50, _ => exact ⟨6, 6, z07_50⟩
  | 51, _ => exact ⟨6, 6, z07_51⟩
  | 52, _ => exact ⟨6, 6, z07_52⟩
  | 53, _ => exact ⟨6, 6, z07_53⟩
  | 54, _ => exact ⟨6, 6, z07_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
