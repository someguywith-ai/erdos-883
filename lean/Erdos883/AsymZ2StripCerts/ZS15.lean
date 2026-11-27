import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 15`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z15_00 : stripOneZ 15 0 6 6 = true := by
  decide +kernel

theorem z15_01 : stripOneZ 15 1 6 6 = true := by
  decide +kernel

theorem z15_02 : stripOneZ 15 2 6 6 = true := by
  decide +kernel

theorem z15_03 : stripOneZ 15 3 6 6 = true := by
  decide +kernel

theorem z15_04 : stripOneZ 15 4 6 6 = true := by
  decide +kernel

theorem z15_05 : stripOneZ 15 5 6 6 = true := by
  decide +kernel

theorem z15_06 : stripOneZ 15 6 6 6 = true := by
  decide +kernel

theorem z15_07 : stripOneZ 15 7 6 6 = true := by
  decide +kernel

theorem z15_08 : stripOneZ 15 8 6 6 = true := by
  decide +kernel

theorem z15_09 : stripOneZ 15 9 6 6 = true := by
  decide +kernel

theorem z15_10 : stripOneZ 15 10 6 6 = true := by
  decide +kernel

theorem z15_11 : stripOneZ 15 11 6 6 = true := by
  decide +kernel

theorem z15_12 : stripOneZ 15 12 6 6 = true := by
  decide +kernel

theorem z15_13 : stripOneZ 15 13 6 6 = true := by
  decide +kernel

theorem z15_14 : stripOneZ 15 14 6 6 = true := by
  decide +kernel

theorem z15_15 : stripOneZ 15 15 6 6 = true := by
  decide +kernel

theorem z15_16 : stripOneZ 15 16 6 6 = true := by
  decide +kernel

theorem z15_17 : stripOneZ 15 17 6 6 = true := by
  decide +kernel

theorem z15_18 : stripOneZ 15 18 6 6 = true := by
  decide +kernel

theorem z15_19 : stripOneZ 15 19 6 6 = true := by
  decide +kernel

theorem z15_20 : stripOneZ 15 20 6 6 = true := by
  decide +kernel

theorem z15_21 : stripOneZ 15 21 6 6 = true := by
  decide +kernel

theorem z15_22 : stripOneZ 15 22 6 6 = true := by
  decide +kernel

theorem z15_23 : stripOneZ 15 23 6 6 = true := by
  decide +kernel

theorem z15_24 : stripOneZ 15 24 6 6 = true := by
  decide +kernel

theorem z15_25 : stripOneZ 15 25 6 6 = true := by
  decide +kernel

theorem z15_26 : stripOneZ 15 26 6 6 = true := by
  decide +kernel

theorem z15_27 : stripOneZ 15 27 6 6 = true := by
  decide +kernel

theorem z15_28 : stripOneZ 15 28 6 6 = true := by
  decide +kernel

theorem z15_29 : stripOneZ 15 29 6 6 = true := by
  decide +kernel

theorem z15_30 : stripOneZ 15 30 6 6 = true := by
  decide +kernel

theorem z15_31 : stripOneZ 15 31 6 6 = true := by
  decide +kernel

theorem z15_32 : stripOneZ 15 32 6 6 = true := by
  decide +kernel

theorem z15_33 : stripOneZ 15 33 6 6 = true := by
  decide +kernel

theorem z15_34 : stripOneZ 15 34 6 6 = true := by
  decide +kernel

theorem z15_35 : stripOneZ 15 35 6 6 = true := by
  decide +kernel

theorem z15_36 : stripOneZ 15 36 6 6 = true := by
  decide +kernel

theorem z15_37 : stripOneZ 15 37 6 6 = true := by
  decide +kernel

theorem z15_38 : stripOneZ 15 38 6 6 = true := by
  decide +kernel

theorem z15_39 : stripOneZ 15 39 6 6 = true := by
  decide +kernel

theorem z15_40 : stripOneZ 15 40 6 6 = true := by
  decide +kernel

theorem z15_41 : stripOneZ 15 41 6 6 = true := by
  decide +kernel

theorem z15_42 : stripOneZ 15 42 6 6 = true := by
  decide +kernel

theorem z15_43 : stripOneZ 15 43 6 6 = true := by
  decide +kernel

theorem z15_44 : stripOneZ 15 44 6 6 = true := by
  decide +kernel

theorem z15_45 : stripOneZ 15 45 6 6 = true := by
  decide +kernel

theorem z15_46 : stripOneZ 15 46 6 6 = true := by
  decide +kernel

theorem z15_47 : stripOneZ 15 47 6 6 = true := by
  decide +kernel

theorem z15_48 : stripOneZ 15 48 6 6 = true := by
  decide +kernel

theorem z15_49 : stripOneZ 15 49 6 6 = true := by
  decide +kernel

theorem z15_50 : stripOneZ 15 50 6 6 = true := by
  decide +kernel

theorem z15_51 : stripOneZ 15 51 6 6 = true := by
  decide +kernel

theorem z15_52 : stripOneZ 15 52 6 6 = true := by
  decide +kernel

theorem z15_53 : stripOneZ 15 53 6 6 = true := by
  decide +kernel

theorem z15_54 : stripOneZ 15 54 6 6 = true := by
  decide +kernel

theorem len15 : (stripSubs 15).length = 55 := by decide +kernel

theorem passes15 : StripPassesZ 15 := by
  intro i hi
  rw [len15] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z15_00⟩
  | 1, _ => exact ⟨6, 6, z15_01⟩
  | 2, _ => exact ⟨6, 6, z15_02⟩
  | 3, _ => exact ⟨6, 6, z15_03⟩
  | 4, _ => exact ⟨6, 6, z15_04⟩
  | 5, _ => exact ⟨6, 6, z15_05⟩
  | 6, _ => exact ⟨6, 6, z15_06⟩
  | 7, _ => exact ⟨6, 6, z15_07⟩
  | 8, _ => exact ⟨6, 6, z15_08⟩
  | 9, _ => exact ⟨6, 6, z15_09⟩
  | 10, _ => exact ⟨6, 6, z15_10⟩
  | 11, _ => exact ⟨6, 6, z15_11⟩
  | 12, _ => exact ⟨6, 6, z15_12⟩
  | 13, _ => exact ⟨6, 6, z15_13⟩
  | 14, _ => exact ⟨6, 6, z15_14⟩
  | 15, _ => exact ⟨6, 6, z15_15⟩
  | 16, _ => exact ⟨6, 6, z15_16⟩
  | 17, _ => exact ⟨6, 6, z15_17⟩
  | 18, _ => exact ⟨6, 6, z15_18⟩
  | 19, _ => exact ⟨6, 6, z15_19⟩
  | 20, _ => exact ⟨6, 6, z15_20⟩
  | 21, _ => exact ⟨6, 6, z15_21⟩
  | 22, _ => exact ⟨6, 6, z15_22⟩
  | 23, _ => exact ⟨6, 6, z15_23⟩
  | 24, _ => exact ⟨6, 6, z15_24⟩
  | 25, _ => exact ⟨6, 6, z15_25⟩
  | 26, _ => exact ⟨6, 6, z15_26⟩
  | 27, _ => exact ⟨6, 6, z15_27⟩
  | 28, _ => exact ⟨6, 6, z15_28⟩
  | 29, _ => exact ⟨6, 6, z15_29⟩
  | 30, _ => exact ⟨6, 6, z15_30⟩
  | 31, _ => exact ⟨6, 6, z15_31⟩
  | 32, _ => exact ⟨6, 6, z15_32⟩
  | 33, _ => exact ⟨6, 6, z15_33⟩
  | 34, _ => exact ⟨6, 6, z15_34⟩
  | 35, _ => exact ⟨6, 6, z15_35⟩
  | 36, _ => exact ⟨6, 6, z15_36⟩
  | 37, _ => exact ⟨6, 6, z15_37⟩
  | 38, _ => exact ⟨6, 6, z15_38⟩
  | 39, _ => exact ⟨6, 6, z15_39⟩
  | 40, _ => exact ⟨6, 6, z15_40⟩
  | 41, _ => exact ⟨6, 6, z15_41⟩
  | 42, _ => exact ⟨6, 6, z15_42⟩
  | 43, _ => exact ⟨6, 6, z15_43⟩
  | 44, _ => exact ⟨6, 6, z15_44⟩
  | 45, _ => exact ⟨6, 6, z15_45⟩
  | 46, _ => exact ⟨6, 6, z15_46⟩
  | 47, _ => exact ⟨6, 6, z15_47⟩
  | 48, _ => exact ⟨6, 6, z15_48⟩
  | 49, _ => exact ⟨6, 6, z15_49⟩
  | 50, _ => exact ⟨6, 6, z15_50⟩
  | 51, _ => exact ⟨6, 6, z15_51⟩
  | 52, _ => exact ⟨6, 6, z15_52⟩
  | 53, _ => exact ⟨6, 6, z15_53⟩
  | 54, _ => exact ⟨6, 6, z15_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
