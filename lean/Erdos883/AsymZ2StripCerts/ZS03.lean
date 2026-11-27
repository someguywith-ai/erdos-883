import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 3`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z03_00 : stripOneZ 3 0 6 6 = true := by
  decide +kernel

theorem z03_01 : stripOneZ 3 1 6 6 = true := by
  decide +kernel

theorem z03_02 : stripOneZ 3 2 6 6 = true := by
  decide +kernel

theorem z03_03 : stripOneZ 3 3 6 6 = true := by
  decide +kernel

theorem z03_04 : stripOneZ 3 4 6 6 = true := by
  decide +kernel

theorem z03_05 : stripOneZ 3 5 6 6 = true := by
  decide +kernel

theorem z03_06 : stripOneZ 3 6 6 6 = true := by
  decide +kernel

theorem z03_07 : stripOneZ 3 7 6 6 = true := by
  decide +kernel

theorem z03_08 : stripOneZ 3 8 6 6 = true := by
  decide +kernel

theorem z03_09 : stripOneZ 3 9 6 6 = true := by
  decide +kernel

theorem z03_10 : stripOneZ 3 10 6 6 = true := by
  decide +kernel

theorem z03_11 : stripOneZ 3 11 6 6 = true := by
  decide +kernel

theorem z03_12 : stripOneZ 3 12 6 6 = true := by
  decide +kernel

theorem z03_13 : stripOneZ 3 13 6 6 = true := by
  decide +kernel

theorem z03_14 : stripOneZ 3 14 6 6 = true := by
  decide +kernel

theorem z03_15 : stripOneZ 3 15 6 6 = true := by
  decide +kernel

theorem z03_16 : stripOneZ 3 16 6 6 = true := by
  decide +kernel

theorem z03_17 : stripOneZ 3 17 6 6 = true := by
  decide +kernel

theorem z03_18 : stripOneZ 3 18 6 6 = true := by
  decide +kernel

theorem z03_19 : stripOneZ 3 19 6 6 = true := by
  decide +kernel

theorem z03_20 : stripOneZ 3 20 6 6 = true := by
  decide +kernel

theorem z03_21 : stripOneZ 3 21 6 6 = true := by
  decide +kernel

theorem z03_22 : stripOneZ 3 22 6 6 = true := by
  decide +kernel

theorem z03_23 : stripOneZ 3 23 6 6 = true := by
  decide +kernel

theorem z03_24 : stripOneZ 3 24 6 6 = true := by
  decide +kernel

theorem z03_25 : stripOneZ 3 25 6 6 = true := by
  decide +kernel

theorem z03_26 : stripOneZ 3 26 6 6 = true := by
  decide +kernel

theorem z03_27 : stripOneZ 3 27 6 6 = true := by
  decide +kernel

theorem z03_28 : stripOneZ 3 28 6 6 = true := by
  decide +kernel

theorem z03_29 : stripOneZ 3 29 6 6 = true := by
  decide +kernel

theorem z03_30 : stripOneZ 3 30 6 6 = true := by
  decide +kernel

theorem z03_31 : stripOneZ 3 31 6 6 = true := by
  decide +kernel

theorem z03_32 : stripOneZ 3 32 6 6 = true := by
  decide +kernel

theorem z03_33 : stripOneZ 3 33 6 6 = true := by
  decide +kernel

theorem z03_34 : stripOneZ 3 34 6 6 = true := by
  decide +kernel

theorem z03_35 : stripOneZ 3 35 6 6 = true := by
  decide +kernel

theorem z03_36 : stripOneZ 3 36 6 6 = true := by
  decide +kernel

theorem z03_37 : stripOneZ 3 37 6 6 = true := by
  decide +kernel

theorem z03_38 : stripOneZ 3 38 6 6 = true := by
  decide +kernel

theorem z03_39 : stripOneZ 3 39 6 6 = true := by
  decide +kernel

theorem z03_40 : stripOneZ 3 40 6 6 = true := by
  decide +kernel

theorem z03_41 : stripOneZ 3 41 6 6 = true := by
  decide +kernel

theorem z03_42 : stripOneZ 3 42 6 6 = true := by
  decide +kernel

theorem z03_43 : stripOneZ 3 43 6 6 = true := by
  decide +kernel

theorem z03_44 : stripOneZ 3 44 6 6 = true := by
  decide +kernel

theorem z03_45 : stripOneZ 3 45 6 6 = true := by
  decide +kernel

theorem z03_46 : stripOneZ 3 46 6 6 = true := by
  decide +kernel

theorem z03_47 : stripOneZ 3 47 6 6 = true := by
  decide +kernel

theorem z03_48 : stripOneZ 3 48 6 6 = true := by
  decide +kernel

theorem z03_49 : stripOneZ 3 49 6 6 = true := by
  decide +kernel

theorem z03_50 : stripOneZ 3 50 6 6 = true := by
  decide +kernel

theorem z03_51 : stripOneZ 3 51 6 6 = true := by
  decide +kernel

theorem z03_52 : stripOneZ 3 52 6 6 = true := by
  decide +kernel

theorem z03_53 : stripOneZ 3 53 6 6 = true := by
  decide +kernel

theorem z03_54 : stripOneZ 3 54 6 6 = true := by
  decide +kernel

theorem len03 : (stripSubs 3).length = 55 := by decide +kernel

theorem passes03 : StripPassesZ 3 := by
  intro i hi
  rw [len03] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z03_00⟩
  | 1, _ => exact ⟨6, 6, z03_01⟩
  | 2, _ => exact ⟨6, 6, z03_02⟩
  | 3, _ => exact ⟨6, 6, z03_03⟩
  | 4, _ => exact ⟨6, 6, z03_04⟩
  | 5, _ => exact ⟨6, 6, z03_05⟩
  | 6, _ => exact ⟨6, 6, z03_06⟩
  | 7, _ => exact ⟨6, 6, z03_07⟩
  | 8, _ => exact ⟨6, 6, z03_08⟩
  | 9, _ => exact ⟨6, 6, z03_09⟩
  | 10, _ => exact ⟨6, 6, z03_10⟩
  | 11, _ => exact ⟨6, 6, z03_11⟩
  | 12, _ => exact ⟨6, 6, z03_12⟩
  | 13, _ => exact ⟨6, 6, z03_13⟩
  | 14, _ => exact ⟨6, 6, z03_14⟩
  | 15, _ => exact ⟨6, 6, z03_15⟩
  | 16, _ => exact ⟨6, 6, z03_16⟩
  | 17, _ => exact ⟨6, 6, z03_17⟩
  | 18, _ => exact ⟨6, 6, z03_18⟩
  | 19, _ => exact ⟨6, 6, z03_19⟩
  | 20, _ => exact ⟨6, 6, z03_20⟩
  | 21, _ => exact ⟨6, 6, z03_21⟩
  | 22, _ => exact ⟨6, 6, z03_22⟩
  | 23, _ => exact ⟨6, 6, z03_23⟩
  | 24, _ => exact ⟨6, 6, z03_24⟩
  | 25, _ => exact ⟨6, 6, z03_25⟩
  | 26, _ => exact ⟨6, 6, z03_26⟩
  | 27, _ => exact ⟨6, 6, z03_27⟩
  | 28, _ => exact ⟨6, 6, z03_28⟩
  | 29, _ => exact ⟨6, 6, z03_29⟩
  | 30, _ => exact ⟨6, 6, z03_30⟩
  | 31, _ => exact ⟨6, 6, z03_31⟩
  | 32, _ => exact ⟨6, 6, z03_32⟩
  | 33, _ => exact ⟨6, 6, z03_33⟩
  | 34, _ => exact ⟨6, 6, z03_34⟩
  | 35, _ => exact ⟨6, 6, z03_35⟩
  | 36, _ => exact ⟨6, 6, z03_36⟩
  | 37, _ => exact ⟨6, 6, z03_37⟩
  | 38, _ => exact ⟨6, 6, z03_38⟩
  | 39, _ => exact ⟨6, 6, z03_39⟩
  | 40, _ => exact ⟨6, 6, z03_40⟩
  | 41, _ => exact ⟨6, 6, z03_41⟩
  | 42, _ => exact ⟨6, 6, z03_42⟩
  | 43, _ => exact ⟨6, 6, z03_43⟩
  | 44, _ => exact ⟨6, 6, z03_44⟩
  | 45, _ => exact ⟨6, 6, z03_45⟩
  | 46, _ => exact ⟨6, 6, z03_46⟩
  | 47, _ => exact ⟨6, 6, z03_47⟩
  | 48, _ => exact ⟨6, 6, z03_48⟩
  | 49, _ => exact ⟨6, 6, z03_49⟩
  | 50, _ => exact ⟨6, 6, z03_50⟩
  | 51, _ => exact ⟨6, 6, z03_51⟩
  | 52, _ => exact ⟨6, 6, z03_52⟩
  | 53, _ => exact ⟨6, 6, z03_53⟩
  | 54, _ => exact ⟨6, 6, z03_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
