import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 1`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z01_00 : stripOneZ 1 0 6 6 = true := by
  decide +kernel

theorem z01_01 : stripOneZ 1 1 6 6 = true := by
  decide +kernel

theorem z01_02 : stripOneZ 1 2 6 6 = true := by
  decide +kernel

theorem z01_03 : stripOneZ 1 3 6 6 = true := by
  decide +kernel

theorem z01_04 : stripOneZ 1 4 6 6 = true := by
  decide +kernel

theorem z01_05 : stripOneZ 1 5 6 6 = true := by
  decide +kernel

theorem z01_06 : stripOneZ 1 6 6 6 = true := by
  decide +kernel

theorem z01_07 : stripOneZ 1 7 6 6 = true := by
  decide +kernel

theorem z01_08 : stripOneZ 1 8 6 6 = true := by
  decide +kernel

theorem z01_09 : stripOneZ 1 9 6 6 = true := by
  decide +kernel

theorem z01_10 : stripOneZ 1 10 6 6 = true := by
  decide +kernel

theorem z01_11 : stripOneZ 1 11 6 6 = true := by
  decide +kernel

theorem z01_12 : stripOneZ 1 12 6 6 = true := by
  decide +kernel

theorem z01_13 : stripOneZ 1 13 6 6 = true := by
  decide +kernel

theorem z01_14 : stripOneZ 1 14 6 6 = true := by
  decide +kernel

theorem z01_15 : stripOneZ 1 15 6 6 = true := by
  decide +kernel

theorem z01_16 : stripOneZ 1 16 6 6 = true := by
  decide +kernel

theorem z01_17 : stripOneZ 1 17 6 6 = true := by
  decide +kernel

theorem z01_18 : stripOneZ 1 18 6 6 = true := by
  decide +kernel

theorem z01_19 : stripOneZ 1 19 6 6 = true := by
  decide +kernel

theorem z01_20 : stripOneZ 1 20 6 6 = true := by
  decide +kernel

theorem z01_21 : stripOneZ 1 21 6 6 = true := by
  decide +kernel

theorem z01_22 : stripOneZ 1 22 6 6 = true := by
  decide +kernel

theorem z01_23 : stripOneZ 1 23 6 6 = true := by
  decide +kernel

theorem z01_24 : stripOneZ 1 24 6 6 = true := by
  decide +kernel

theorem z01_25 : stripOneZ 1 25 6 6 = true := by
  decide +kernel

theorem z01_26 : stripOneZ 1 26 6 6 = true := by
  decide +kernel

theorem z01_27 : stripOneZ 1 27 6 6 = true := by
  decide +kernel

theorem z01_28 : stripOneZ 1 28 6 6 = true := by
  decide +kernel

theorem z01_29 : stripOneZ 1 29 6 6 = true := by
  decide +kernel

theorem z01_30 : stripOneZ 1 30 6 6 = true := by
  decide +kernel

theorem z01_31 : stripOneZ 1 31 6 6 = true := by
  decide +kernel

theorem z01_32 : stripOneZ 1 32 6 6 = true := by
  decide +kernel

theorem z01_33 : stripOneZ 1 33 6 6 = true := by
  decide +kernel

theorem z01_34 : stripOneZ 1 34 6 6 = true := by
  decide +kernel

theorem z01_35 : stripOneZ 1 35 6 6 = true := by
  decide +kernel

theorem z01_36 : stripOneZ 1 36 6 6 = true := by
  decide +kernel

theorem z01_37 : stripOneZ 1 37 6 6 = true := by
  decide +kernel

theorem z01_38 : stripOneZ 1 38 6 6 = true := by
  decide +kernel

theorem z01_39 : stripOneZ 1 39 6 6 = true := by
  decide +kernel

theorem z01_40 : stripOneZ 1 40 6 6 = true := by
  decide +kernel

theorem z01_41 : stripOneZ 1 41 6 6 = true := by
  decide +kernel

theorem z01_42 : stripOneZ 1 42 6 6 = true := by
  decide +kernel

theorem z01_43 : stripOneZ 1 43 6 6 = true := by
  decide +kernel

theorem z01_44 : stripOneZ 1 44 6 6 = true := by
  decide +kernel

theorem z01_45 : stripOneZ 1 45 6 6 = true := by
  decide +kernel

theorem z01_46 : stripOneZ 1 46 6 6 = true := by
  decide +kernel

theorem z01_47 : stripOneZ 1 47 6 6 = true := by
  decide +kernel

theorem z01_48 : stripOneZ 1 48 6 6 = true := by
  decide +kernel

theorem z01_49 : stripOneZ 1 49 6 6 = true := by
  decide +kernel

theorem z01_50 : stripOneZ 1 50 6 6 = true := by
  decide +kernel

theorem z01_51 : stripOneZ 1 51 6 6 = true := by
  decide +kernel

theorem z01_52 : stripOneZ 1 52 6 6 = true := by
  decide +kernel

theorem z01_53 : stripOneZ 1 53 6 6 = true := by
  decide +kernel

theorem z01_54 : stripOneZ 1 54 6 6 = true := by
  decide +kernel

theorem len01 : (stripSubs 1).length = 55 := by decide +kernel

theorem passes01 : StripPassesZ 1 := by
  intro i hi
  rw [len01] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z01_00⟩
  | 1, _ => exact ⟨6, 6, z01_01⟩
  | 2, _ => exact ⟨6, 6, z01_02⟩
  | 3, _ => exact ⟨6, 6, z01_03⟩
  | 4, _ => exact ⟨6, 6, z01_04⟩
  | 5, _ => exact ⟨6, 6, z01_05⟩
  | 6, _ => exact ⟨6, 6, z01_06⟩
  | 7, _ => exact ⟨6, 6, z01_07⟩
  | 8, _ => exact ⟨6, 6, z01_08⟩
  | 9, _ => exact ⟨6, 6, z01_09⟩
  | 10, _ => exact ⟨6, 6, z01_10⟩
  | 11, _ => exact ⟨6, 6, z01_11⟩
  | 12, _ => exact ⟨6, 6, z01_12⟩
  | 13, _ => exact ⟨6, 6, z01_13⟩
  | 14, _ => exact ⟨6, 6, z01_14⟩
  | 15, _ => exact ⟨6, 6, z01_15⟩
  | 16, _ => exact ⟨6, 6, z01_16⟩
  | 17, _ => exact ⟨6, 6, z01_17⟩
  | 18, _ => exact ⟨6, 6, z01_18⟩
  | 19, _ => exact ⟨6, 6, z01_19⟩
  | 20, _ => exact ⟨6, 6, z01_20⟩
  | 21, _ => exact ⟨6, 6, z01_21⟩
  | 22, _ => exact ⟨6, 6, z01_22⟩
  | 23, _ => exact ⟨6, 6, z01_23⟩
  | 24, _ => exact ⟨6, 6, z01_24⟩
  | 25, _ => exact ⟨6, 6, z01_25⟩
  | 26, _ => exact ⟨6, 6, z01_26⟩
  | 27, _ => exact ⟨6, 6, z01_27⟩
  | 28, _ => exact ⟨6, 6, z01_28⟩
  | 29, _ => exact ⟨6, 6, z01_29⟩
  | 30, _ => exact ⟨6, 6, z01_30⟩
  | 31, _ => exact ⟨6, 6, z01_31⟩
  | 32, _ => exact ⟨6, 6, z01_32⟩
  | 33, _ => exact ⟨6, 6, z01_33⟩
  | 34, _ => exact ⟨6, 6, z01_34⟩
  | 35, _ => exact ⟨6, 6, z01_35⟩
  | 36, _ => exact ⟨6, 6, z01_36⟩
  | 37, _ => exact ⟨6, 6, z01_37⟩
  | 38, _ => exact ⟨6, 6, z01_38⟩
  | 39, _ => exact ⟨6, 6, z01_39⟩
  | 40, _ => exact ⟨6, 6, z01_40⟩
  | 41, _ => exact ⟨6, 6, z01_41⟩
  | 42, _ => exact ⟨6, 6, z01_42⟩
  | 43, _ => exact ⟨6, 6, z01_43⟩
  | 44, _ => exact ⟨6, 6, z01_44⟩
  | 45, _ => exact ⟨6, 6, z01_45⟩
  | 46, _ => exact ⟨6, 6, z01_46⟩
  | 47, _ => exact ⟨6, 6, z01_47⟩
  | 48, _ => exact ⟨6, 6, z01_48⟩
  | 49, _ => exact ⟨6, 6, z01_49⟩
  | 50, _ => exact ⟨6, 6, z01_50⟩
  | 51, _ => exact ⟨6, 6, z01_51⟩
  | 52, _ => exact ⟨6, 6, z01_52⟩
  | 53, _ => exact ⟨6, 6, z01_53⟩
  | 54, _ => exact ⟨6, 6, z01_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
