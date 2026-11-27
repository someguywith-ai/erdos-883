import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 12`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z12_00 : stripOneZ 12 0 6 6 = true := by
  decide +kernel

theorem z12_01 : stripOneZ 12 1 6 6 = true := by
  decide +kernel

theorem z12_02 : stripOneZ 12 2 6 6 = true := by
  decide +kernel

theorem z12_03 : stripOneZ 12 3 6 6 = true := by
  decide +kernel

theorem z12_04 : stripOneZ 12 4 6 6 = true := by
  decide +kernel

theorem z12_05 : stripOneZ 12 5 6 6 = true := by
  decide +kernel

theorem z12_06 : stripOneZ 12 6 6 6 = true := by
  decide +kernel

theorem z12_07 : stripOneZ 12 7 6 6 = true := by
  decide +kernel

theorem z12_08 : stripOneZ 12 8 6 6 = true := by
  decide +kernel

theorem z12_09 : stripOneZ 12 9 6 6 = true := by
  decide +kernel

theorem z12_10 : stripOneZ 12 10 6 6 = true := by
  decide +kernel

theorem z12_11 : stripOneZ 12 11 6 6 = true := by
  decide +kernel

theorem z12_12 : stripOneZ 12 12 6 6 = true := by
  decide +kernel

theorem z12_13 : stripOneZ 12 13 6 6 = true := by
  decide +kernel

theorem z12_14 : stripOneZ 12 14 6 6 = true := by
  decide +kernel

theorem z12_15 : stripOneZ 12 15 6 6 = true := by
  decide +kernel

theorem z12_16 : stripOneZ 12 16 6 6 = true := by
  decide +kernel

theorem z12_17 : stripOneZ 12 17 6 6 = true := by
  decide +kernel

theorem z12_18 : stripOneZ 12 18 6 6 = true := by
  decide +kernel

theorem z12_19 : stripOneZ 12 19 6 6 = true := by
  decide +kernel

theorem z12_20 : stripOneZ 12 20 6 6 = true := by
  decide +kernel

theorem z12_21 : stripOneZ 12 21 6 6 = true := by
  decide +kernel

theorem z12_22 : stripOneZ 12 22 6 6 = true := by
  decide +kernel

theorem z12_23 : stripOneZ 12 23 6 6 = true := by
  decide +kernel

theorem z12_24 : stripOneZ 12 24 6 6 = true := by
  decide +kernel

theorem z12_25 : stripOneZ 12 25 6 6 = true := by
  decide +kernel

theorem z12_26 : stripOneZ 12 26 6 6 = true := by
  decide +kernel

theorem z12_27 : stripOneZ 12 27 6 6 = true := by
  decide +kernel

theorem z12_28 : stripOneZ 12 28 6 6 = true := by
  decide +kernel

theorem z12_29 : stripOneZ 12 29 6 6 = true := by
  decide +kernel

theorem z12_30 : stripOneZ 12 30 6 6 = true := by
  decide +kernel

theorem z12_31 : stripOneZ 12 31 6 6 = true := by
  decide +kernel

theorem z12_32 : stripOneZ 12 32 6 6 = true := by
  decide +kernel

theorem z12_33 : stripOneZ 12 33 6 6 = true := by
  decide +kernel

theorem z12_34 : stripOneZ 12 34 6 6 = true := by
  decide +kernel

theorem z12_35 : stripOneZ 12 35 6 6 = true := by
  decide +kernel

theorem z12_36 : stripOneZ 12 36 6 6 = true := by
  decide +kernel

theorem z12_37 : stripOneZ 12 37 6 6 = true := by
  decide +kernel

theorem z12_38 : stripOneZ 12 38 6 6 = true := by
  decide +kernel

theorem z12_39 : stripOneZ 12 39 6 6 = true := by
  decide +kernel

theorem z12_40 : stripOneZ 12 40 6 6 = true := by
  decide +kernel

theorem z12_41 : stripOneZ 12 41 6 6 = true := by
  decide +kernel

theorem z12_42 : stripOneZ 12 42 6 6 = true := by
  decide +kernel

theorem z12_43 : stripOneZ 12 43 6 6 = true := by
  decide +kernel

theorem z12_44 : stripOneZ 12 44 6 6 = true := by
  decide +kernel

theorem z12_45 : stripOneZ 12 45 6 6 = true := by
  decide +kernel

theorem z12_46 : stripOneZ 12 46 6 6 = true := by
  decide +kernel

theorem z12_47 : stripOneZ 12 47 6 6 = true := by
  decide +kernel

theorem z12_48 : stripOneZ 12 48 6 6 = true := by
  decide +kernel

theorem z12_49 : stripOneZ 12 49 6 6 = true := by
  decide +kernel

theorem z12_50 : stripOneZ 12 50 6 6 = true := by
  decide +kernel

theorem z12_51 : stripOneZ 12 51 6 6 = true := by
  decide +kernel

theorem z12_52 : stripOneZ 12 52 6 6 = true := by
  decide +kernel

theorem z12_53 : stripOneZ 12 53 6 6 = true := by
  decide +kernel

theorem z12_54 : stripOneZ 12 54 6 6 = true := by
  decide +kernel

theorem len12 : (stripSubs 12).length = 55 := by decide +kernel

theorem passes12 : StripPassesZ 12 := by
  intro i hi
  rw [len12] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z12_00⟩
  | 1, _ => exact ⟨6, 6, z12_01⟩
  | 2, _ => exact ⟨6, 6, z12_02⟩
  | 3, _ => exact ⟨6, 6, z12_03⟩
  | 4, _ => exact ⟨6, 6, z12_04⟩
  | 5, _ => exact ⟨6, 6, z12_05⟩
  | 6, _ => exact ⟨6, 6, z12_06⟩
  | 7, _ => exact ⟨6, 6, z12_07⟩
  | 8, _ => exact ⟨6, 6, z12_08⟩
  | 9, _ => exact ⟨6, 6, z12_09⟩
  | 10, _ => exact ⟨6, 6, z12_10⟩
  | 11, _ => exact ⟨6, 6, z12_11⟩
  | 12, _ => exact ⟨6, 6, z12_12⟩
  | 13, _ => exact ⟨6, 6, z12_13⟩
  | 14, _ => exact ⟨6, 6, z12_14⟩
  | 15, _ => exact ⟨6, 6, z12_15⟩
  | 16, _ => exact ⟨6, 6, z12_16⟩
  | 17, _ => exact ⟨6, 6, z12_17⟩
  | 18, _ => exact ⟨6, 6, z12_18⟩
  | 19, _ => exact ⟨6, 6, z12_19⟩
  | 20, _ => exact ⟨6, 6, z12_20⟩
  | 21, _ => exact ⟨6, 6, z12_21⟩
  | 22, _ => exact ⟨6, 6, z12_22⟩
  | 23, _ => exact ⟨6, 6, z12_23⟩
  | 24, _ => exact ⟨6, 6, z12_24⟩
  | 25, _ => exact ⟨6, 6, z12_25⟩
  | 26, _ => exact ⟨6, 6, z12_26⟩
  | 27, _ => exact ⟨6, 6, z12_27⟩
  | 28, _ => exact ⟨6, 6, z12_28⟩
  | 29, _ => exact ⟨6, 6, z12_29⟩
  | 30, _ => exact ⟨6, 6, z12_30⟩
  | 31, _ => exact ⟨6, 6, z12_31⟩
  | 32, _ => exact ⟨6, 6, z12_32⟩
  | 33, _ => exact ⟨6, 6, z12_33⟩
  | 34, _ => exact ⟨6, 6, z12_34⟩
  | 35, _ => exact ⟨6, 6, z12_35⟩
  | 36, _ => exact ⟨6, 6, z12_36⟩
  | 37, _ => exact ⟨6, 6, z12_37⟩
  | 38, _ => exact ⟨6, 6, z12_38⟩
  | 39, _ => exact ⟨6, 6, z12_39⟩
  | 40, _ => exact ⟨6, 6, z12_40⟩
  | 41, _ => exact ⟨6, 6, z12_41⟩
  | 42, _ => exact ⟨6, 6, z12_42⟩
  | 43, _ => exact ⟨6, 6, z12_43⟩
  | 44, _ => exact ⟨6, 6, z12_44⟩
  | 45, _ => exact ⟨6, 6, z12_45⟩
  | 46, _ => exact ⟨6, 6, z12_46⟩
  | 47, _ => exact ⟨6, 6, z12_47⟩
  | 48, _ => exact ⟨6, 6, z12_48⟩
  | 49, _ => exact ⟨6, 6, z12_49⟩
  | 50, _ => exact ⟨6, 6, z12_50⟩
  | 51, _ => exact ⟨6, 6, z12_51⟩
  | 52, _ => exact ⟨6, 6, z12_52⟩
  | 53, _ => exact ⟨6, 6, z12_53⟩
  | 54, _ => exact ⟨6, 6, z12_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
