import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 19`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z19_00 : stripOneZ 19 0 6 6 = true := by
  decide +kernel

theorem z19_01 : stripOneZ 19 1 6 6 = true := by
  decide +kernel

theorem z19_02 : stripOneZ 19 2 6 6 = true := by
  decide +kernel

theorem z19_03 : stripOneZ 19 3 6 6 = true := by
  decide +kernel

theorem z19_04 : stripOneZ 19 4 6 6 = true := by
  decide +kernel

theorem z19_05 : stripOneZ 19 5 6 6 = true := by
  decide +kernel

theorem z19_06 : stripOneZ 19 6 6 6 = true := by
  decide +kernel

theorem z19_07 : stripOneZ 19 7 6 6 = true := by
  decide +kernel

theorem z19_08 : stripOneZ 19 8 6 6 = true := by
  decide +kernel

theorem z19_09 : stripOneZ 19 9 6 6 = true := by
  decide +kernel

theorem z19_10 : stripOneZ 19 10 6 6 = true := by
  decide +kernel

theorem z19_11 : stripOneZ 19 11 6 6 = true := by
  decide +kernel

theorem z19_12 : stripOneZ 19 12 6 6 = true := by
  decide +kernel

theorem z19_13 : stripOneZ 19 13 6 6 = true := by
  decide +kernel

theorem z19_14 : stripOneZ 19 14 6 6 = true := by
  decide +kernel

theorem z19_15 : stripOneZ 19 15 6 6 = true := by
  decide +kernel

theorem z19_16 : stripOneZ 19 16 6 6 = true := by
  decide +kernel

theorem z19_17 : stripOneZ 19 17 6 6 = true := by
  decide +kernel

theorem z19_18 : stripOneZ 19 18 6 6 = true := by
  decide +kernel

theorem z19_19 : stripOneZ 19 19 6 6 = true := by
  decide +kernel

theorem z19_20 : stripOneZ 19 20 6 6 = true := by
  decide +kernel

theorem z19_21 : stripOneZ 19 21 6 6 = true := by
  decide +kernel

theorem z19_22 : stripOneZ 19 22 6 6 = true := by
  decide +kernel

theorem z19_23 : stripOneZ 19 23 6 6 = true := by
  decide +kernel

theorem z19_24 : stripOneZ 19 24 6 6 = true := by
  decide +kernel

theorem z19_25 : stripOneZ 19 25 6 6 = true := by
  decide +kernel

theorem z19_26 : stripOneZ 19 26 6 6 = true := by
  decide +kernel

theorem z19_27 : stripOneZ 19 27 6 6 = true := by
  decide +kernel

theorem z19_28 : stripOneZ 19 28 6 6 = true := by
  decide +kernel

theorem z19_29 : stripOneZ 19 29 6 6 = true := by
  decide +kernel

theorem z19_30 : stripOneZ 19 30 6 6 = true := by
  decide +kernel

theorem z19_31 : stripOneZ 19 31 6 6 = true := by
  decide +kernel

theorem z19_32 : stripOneZ 19 32 6 6 = true := by
  decide +kernel

theorem z19_33 : stripOneZ 19 33 6 6 = true := by
  decide +kernel

theorem z19_34 : stripOneZ 19 34 6 6 = true := by
  decide +kernel

theorem z19_35 : stripOneZ 19 35 6 6 = true := by
  decide +kernel

theorem z19_36 : stripOneZ 19 36 6 6 = true := by
  decide +kernel

theorem z19_37 : stripOneZ 19 37 6 6 = true := by
  decide +kernel

theorem z19_38 : stripOneZ 19 38 6 6 = true := by
  decide +kernel

theorem z19_39 : stripOneZ 19 39 6 6 = true := by
  decide +kernel

theorem z19_40 : stripOneZ 19 40 6 6 = true := by
  decide +kernel

theorem z19_41 : stripOneZ 19 41 6 6 = true := by
  decide +kernel

theorem z19_42 : stripOneZ 19 42 6 6 = true := by
  decide +kernel

theorem z19_43 : stripOneZ 19 43 6 6 = true := by
  decide +kernel

theorem z19_44 : stripOneZ 19 44 6 6 = true := by
  decide +kernel

theorem z19_45 : stripOneZ 19 45 6 6 = true := by
  decide +kernel

theorem z19_46 : stripOneZ 19 46 6 6 = true := by
  decide +kernel

theorem z19_47 : stripOneZ 19 47 6 6 = true := by
  decide +kernel

theorem z19_48 : stripOneZ 19 48 6 6 = true := by
  decide +kernel

theorem z19_49 : stripOneZ 19 49 6 6 = true := by
  decide +kernel

theorem z19_50 : stripOneZ 19 50 6 6 = true := by
  decide +kernel

theorem z19_51 : stripOneZ 19 51 6 6 = true := by
  decide +kernel

theorem z19_52 : stripOneZ 19 52 6 6 = true := by
  decide +kernel

theorem z19_53 : stripOneZ 19 53 6 6 = true := by
  decide +kernel

theorem z19_54 : stripOneZ 19 54 6 6 = true := by
  decide +kernel

theorem len19 : (stripSubs 19).length = 55 := by decide +kernel

theorem passes19 : StripPassesZ 19 := by
  intro i hi
  rw [len19] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z19_00⟩
  | 1, _ => exact ⟨6, 6, z19_01⟩
  | 2, _ => exact ⟨6, 6, z19_02⟩
  | 3, _ => exact ⟨6, 6, z19_03⟩
  | 4, _ => exact ⟨6, 6, z19_04⟩
  | 5, _ => exact ⟨6, 6, z19_05⟩
  | 6, _ => exact ⟨6, 6, z19_06⟩
  | 7, _ => exact ⟨6, 6, z19_07⟩
  | 8, _ => exact ⟨6, 6, z19_08⟩
  | 9, _ => exact ⟨6, 6, z19_09⟩
  | 10, _ => exact ⟨6, 6, z19_10⟩
  | 11, _ => exact ⟨6, 6, z19_11⟩
  | 12, _ => exact ⟨6, 6, z19_12⟩
  | 13, _ => exact ⟨6, 6, z19_13⟩
  | 14, _ => exact ⟨6, 6, z19_14⟩
  | 15, _ => exact ⟨6, 6, z19_15⟩
  | 16, _ => exact ⟨6, 6, z19_16⟩
  | 17, _ => exact ⟨6, 6, z19_17⟩
  | 18, _ => exact ⟨6, 6, z19_18⟩
  | 19, _ => exact ⟨6, 6, z19_19⟩
  | 20, _ => exact ⟨6, 6, z19_20⟩
  | 21, _ => exact ⟨6, 6, z19_21⟩
  | 22, _ => exact ⟨6, 6, z19_22⟩
  | 23, _ => exact ⟨6, 6, z19_23⟩
  | 24, _ => exact ⟨6, 6, z19_24⟩
  | 25, _ => exact ⟨6, 6, z19_25⟩
  | 26, _ => exact ⟨6, 6, z19_26⟩
  | 27, _ => exact ⟨6, 6, z19_27⟩
  | 28, _ => exact ⟨6, 6, z19_28⟩
  | 29, _ => exact ⟨6, 6, z19_29⟩
  | 30, _ => exact ⟨6, 6, z19_30⟩
  | 31, _ => exact ⟨6, 6, z19_31⟩
  | 32, _ => exact ⟨6, 6, z19_32⟩
  | 33, _ => exact ⟨6, 6, z19_33⟩
  | 34, _ => exact ⟨6, 6, z19_34⟩
  | 35, _ => exact ⟨6, 6, z19_35⟩
  | 36, _ => exact ⟨6, 6, z19_36⟩
  | 37, _ => exact ⟨6, 6, z19_37⟩
  | 38, _ => exact ⟨6, 6, z19_38⟩
  | 39, _ => exact ⟨6, 6, z19_39⟩
  | 40, _ => exact ⟨6, 6, z19_40⟩
  | 41, _ => exact ⟨6, 6, z19_41⟩
  | 42, _ => exact ⟨6, 6, z19_42⟩
  | 43, _ => exact ⟨6, 6, z19_43⟩
  | 44, _ => exact ⟨6, 6, z19_44⟩
  | 45, _ => exact ⟨6, 6, z19_45⟩
  | 46, _ => exact ⟨6, 6, z19_46⟩
  | 47, _ => exact ⟨6, 6, z19_47⟩
  | 48, _ => exact ⟨6, 6, z19_48⟩
  | 49, _ => exact ⟨6, 6, z19_49⟩
  | 50, _ => exact ⟨6, 6, z19_50⟩
  | 51, _ => exact ⟨6, 6, z19_51⟩
  | 52, _ => exact ⟨6, 6, z19_52⟩
  | 53, _ => exact ⟨6, 6, z19_53⟩
  | 54, _ => exact ⟨6, 6, z19_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
