import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 16`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z16_00 : stripOneZ 16 0 6 6 = true := by
  decide +kernel

theorem z16_01 : stripOneZ 16 1 6 6 = true := by
  decide +kernel

theorem z16_02 : stripOneZ 16 2 6 6 = true := by
  decide +kernel

theorem z16_03 : stripOneZ 16 3 6 6 = true := by
  decide +kernel

theorem z16_04 : stripOneZ 16 4 6 6 = true := by
  decide +kernel

theorem z16_05 : stripOneZ 16 5 6 6 = true := by
  decide +kernel

theorem z16_06 : stripOneZ 16 6 6 6 = true := by
  decide +kernel

theorem z16_07 : stripOneZ 16 7 6 6 = true := by
  decide +kernel

theorem z16_08 : stripOneZ 16 8 6 6 = true := by
  decide +kernel

theorem z16_09 : stripOneZ 16 9 6 6 = true := by
  decide +kernel

theorem z16_10 : stripOneZ 16 10 6 6 = true := by
  decide +kernel

theorem z16_11 : stripOneZ 16 11 6 6 = true := by
  decide +kernel

theorem z16_12 : stripOneZ 16 12 6 6 = true := by
  decide +kernel

theorem z16_13 : stripOneZ 16 13 6 6 = true := by
  decide +kernel

theorem z16_14 : stripOneZ 16 14 6 6 = true := by
  decide +kernel

theorem z16_15 : stripOneZ 16 15 6 6 = true := by
  decide +kernel

theorem z16_16 : stripOneZ 16 16 6 6 = true := by
  decide +kernel

theorem z16_17 : stripOneZ 16 17 6 6 = true := by
  decide +kernel

theorem z16_18 : stripOneZ 16 18 6 6 = true := by
  decide +kernel

theorem z16_19 : stripOneZ 16 19 6 6 = true := by
  decide +kernel

theorem z16_20 : stripOneZ 16 20 6 6 = true := by
  decide +kernel

theorem z16_21 : stripOneZ 16 21 6 6 = true := by
  decide +kernel

theorem z16_22 : stripOneZ 16 22 6 6 = true := by
  decide +kernel

theorem z16_23 : stripOneZ 16 23 6 6 = true := by
  decide +kernel

theorem z16_24 : stripOneZ 16 24 6 6 = true := by
  decide +kernel

theorem z16_25 : stripOneZ 16 25 6 6 = true := by
  decide +kernel

theorem z16_26 : stripOneZ 16 26 6 6 = true := by
  decide +kernel

theorem z16_27 : stripOneZ 16 27 6 6 = true := by
  decide +kernel

theorem z16_28 : stripOneZ 16 28 6 6 = true := by
  decide +kernel

theorem z16_29 : stripOneZ 16 29 6 6 = true := by
  decide +kernel

theorem z16_30 : stripOneZ 16 30 6 6 = true := by
  decide +kernel

theorem z16_31 : stripOneZ 16 31 6 6 = true := by
  decide +kernel

theorem z16_32 : stripOneZ 16 32 6 6 = true := by
  decide +kernel

theorem z16_33 : stripOneZ 16 33 6 6 = true := by
  decide +kernel

theorem z16_34 : stripOneZ 16 34 6 6 = true := by
  decide +kernel

theorem z16_35 : stripOneZ 16 35 6 6 = true := by
  decide +kernel

theorem z16_36 : stripOneZ 16 36 6 6 = true := by
  decide +kernel

theorem z16_37 : stripOneZ 16 37 6 6 = true := by
  decide +kernel

theorem z16_38 : stripOneZ 16 38 6 6 = true := by
  decide +kernel

theorem z16_39 : stripOneZ 16 39 6 6 = true := by
  decide +kernel

theorem z16_40 : stripOneZ 16 40 6 6 = true := by
  decide +kernel

theorem z16_41 : stripOneZ 16 41 6 6 = true := by
  decide +kernel

theorem z16_42 : stripOneZ 16 42 6 6 = true := by
  decide +kernel

theorem z16_43 : stripOneZ 16 43 6 6 = true := by
  decide +kernel

theorem z16_44 : stripOneZ 16 44 6 6 = true := by
  decide +kernel

theorem z16_45 : stripOneZ 16 45 6 6 = true := by
  decide +kernel

theorem z16_46 : stripOneZ 16 46 6 6 = true := by
  decide +kernel

theorem z16_47 : stripOneZ 16 47 6 6 = true := by
  decide +kernel

theorem z16_48 : stripOneZ 16 48 6 6 = true := by
  decide +kernel

theorem z16_49 : stripOneZ 16 49 6 6 = true := by
  decide +kernel

theorem z16_50 : stripOneZ 16 50 6 6 = true := by
  decide +kernel

theorem z16_51 : stripOneZ 16 51 6 6 = true := by
  decide +kernel

theorem z16_52 : stripOneZ 16 52 6 6 = true := by
  decide +kernel

theorem z16_53 : stripOneZ 16 53 6 6 = true := by
  decide +kernel

theorem z16_54 : stripOneZ 16 54 6 6 = true := by
  decide +kernel

theorem len16 : (stripSubs 16).length = 55 := by decide +kernel

theorem passes16 : StripPassesZ 16 := by
  intro i hi
  rw [len16] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z16_00⟩
  | 1, _ => exact ⟨6, 6, z16_01⟩
  | 2, _ => exact ⟨6, 6, z16_02⟩
  | 3, _ => exact ⟨6, 6, z16_03⟩
  | 4, _ => exact ⟨6, 6, z16_04⟩
  | 5, _ => exact ⟨6, 6, z16_05⟩
  | 6, _ => exact ⟨6, 6, z16_06⟩
  | 7, _ => exact ⟨6, 6, z16_07⟩
  | 8, _ => exact ⟨6, 6, z16_08⟩
  | 9, _ => exact ⟨6, 6, z16_09⟩
  | 10, _ => exact ⟨6, 6, z16_10⟩
  | 11, _ => exact ⟨6, 6, z16_11⟩
  | 12, _ => exact ⟨6, 6, z16_12⟩
  | 13, _ => exact ⟨6, 6, z16_13⟩
  | 14, _ => exact ⟨6, 6, z16_14⟩
  | 15, _ => exact ⟨6, 6, z16_15⟩
  | 16, _ => exact ⟨6, 6, z16_16⟩
  | 17, _ => exact ⟨6, 6, z16_17⟩
  | 18, _ => exact ⟨6, 6, z16_18⟩
  | 19, _ => exact ⟨6, 6, z16_19⟩
  | 20, _ => exact ⟨6, 6, z16_20⟩
  | 21, _ => exact ⟨6, 6, z16_21⟩
  | 22, _ => exact ⟨6, 6, z16_22⟩
  | 23, _ => exact ⟨6, 6, z16_23⟩
  | 24, _ => exact ⟨6, 6, z16_24⟩
  | 25, _ => exact ⟨6, 6, z16_25⟩
  | 26, _ => exact ⟨6, 6, z16_26⟩
  | 27, _ => exact ⟨6, 6, z16_27⟩
  | 28, _ => exact ⟨6, 6, z16_28⟩
  | 29, _ => exact ⟨6, 6, z16_29⟩
  | 30, _ => exact ⟨6, 6, z16_30⟩
  | 31, _ => exact ⟨6, 6, z16_31⟩
  | 32, _ => exact ⟨6, 6, z16_32⟩
  | 33, _ => exact ⟨6, 6, z16_33⟩
  | 34, _ => exact ⟨6, 6, z16_34⟩
  | 35, _ => exact ⟨6, 6, z16_35⟩
  | 36, _ => exact ⟨6, 6, z16_36⟩
  | 37, _ => exact ⟨6, 6, z16_37⟩
  | 38, _ => exact ⟨6, 6, z16_38⟩
  | 39, _ => exact ⟨6, 6, z16_39⟩
  | 40, _ => exact ⟨6, 6, z16_40⟩
  | 41, _ => exact ⟨6, 6, z16_41⟩
  | 42, _ => exact ⟨6, 6, z16_42⟩
  | 43, _ => exact ⟨6, 6, z16_43⟩
  | 44, _ => exact ⟨6, 6, z16_44⟩
  | 45, _ => exact ⟨6, 6, z16_45⟩
  | 46, _ => exact ⟨6, 6, z16_46⟩
  | 47, _ => exact ⟨6, 6, z16_47⟩
  | 48, _ => exact ⟨6, 6, z16_48⟩
  | 49, _ => exact ⟨6, 6, z16_49⟩
  | 50, _ => exact ⟨6, 6, z16_50⟩
  | 51, _ => exact ⟨6, 6, z16_51⟩
  | 52, _ => exact ⟨6, 6, z16_52⟩
  | 53, _ => exact ⟨6, 6, z16_53⟩
  | 54, _ => exact ⟨6, 6, z16_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
