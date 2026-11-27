import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 10`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z10_00 : stripOneZ 10 0 6 6 = true := by
  decide +kernel

theorem z10_01 : stripOneZ 10 1 6 6 = true := by
  decide +kernel

theorem z10_02 : stripOneZ 10 2 6 6 = true := by
  decide +kernel

theorem z10_03 : stripOneZ 10 3 6 6 = true := by
  decide +kernel

theorem z10_04 : stripOneZ 10 4 6 6 = true := by
  decide +kernel

theorem z10_05 : stripOneZ 10 5 6 6 = true := by
  decide +kernel

theorem z10_06 : stripOneZ 10 6 6 6 = true := by
  decide +kernel

theorem z10_07 : stripOneZ 10 7 6 6 = true := by
  decide +kernel

theorem z10_08 : stripOneZ 10 8 6 6 = true := by
  decide +kernel

theorem z10_09 : stripOneZ 10 9 6 6 = true := by
  decide +kernel

theorem z10_10 : stripOneZ 10 10 6 6 = true := by
  decide +kernel

theorem z10_11 : stripOneZ 10 11 6 6 = true := by
  decide +kernel

theorem z10_12 : stripOneZ 10 12 6 6 = true := by
  decide +kernel

theorem z10_13 : stripOneZ 10 13 6 6 = true := by
  decide +kernel

theorem z10_14 : stripOneZ 10 14 6 6 = true := by
  decide +kernel

theorem z10_15 : stripOneZ 10 15 6 6 = true := by
  decide +kernel

theorem z10_16 : stripOneZ 10 16 6 6 = true := by
  decide +kernel

theorem z10_17 : stripOneZ 10 17 6 6 = true := by
  decide +kernel

theorem z10_18 : stripOneZ 10 18 6 6 = true := by
  decide +kernel

theorem z10_19 : stripOneZ 10 19 6 6 = true := by
  decide +kernel

theorem z10_20 : stripOneZ 10 20 6 6 = true := by
  decide +kernel

theorem z10_21 : stripOneZ 10 21 6 6 = true := by
  decide +kernel

theorem z10_22 : stripOneZ 10 22 6 6 = true := by
  decide +kernel

theorem z10_23 : stripOneZ 10 23 6 6 = true := by
  decide +kernel

theorem z10_24 : stripOneZ 10 24 6 6 = true := by
  decide +kernel

theorem z10_25 : stripOneZ 10 25 6 6 = true := by
  decide +kernel

theorem z10_26 : stripOneZ 10 26 6 6 = true := by
  decide +kernel

theorem z10_27 : stripOneZ 10 27 6 6 = true := by
  decide +kernel

theorem z10_28 : stripOneZ 10 28 6 6 = true := by
  decide +kernel

theorem z10_29 : stripOneZ 10 29 6 6 = true := by
  decide +kernel

theorem z10_30 : stripOneZ 10 30 6 6 = true := by
  decide +kernel

theorem z10_31 : stripOneZ 10 31 6 6 = true := by
  decide +kernel

theorem z10_32 : stripOneZ 10 32 6 6 = true := by
  decide +kernel

theorem z10_33 : stripOneZ 10 33 6 6 = true := by
  decide +kernel

theorem z10_34 : stripOneZ 10 34 6 6 = true := by
  decide +kernel

theorem z10_35 : stripOneZ 10 35 6 6 = true := by
  decide +kernel

theorem z10_36 : stripOneZ 10 36 6 6 = true := by
  decide +kernel

theorem z10_37 : stripOneZ 10 37 6 6 = true := by
  decide +kernel

theorem z10_38 : stripOneZ 10 38 6 6 = true := by
  decide +kernel

theorem z10_39 : stripOneZ 10 39 6 6 = true := by
  decide +kernel

theorem z10_40 : stripOneZ 10 40 6 6 = true := by
  decide +kernel

theorem z10_41 : stripOneZ 10 41 6 6 = true := by
  decide +kernel

theorem z10_42 : stripOneZ 10 42 6 6 = true := by
  decide +kernel

theorem z10_43 : stripOneZ 10 43 6 6 = true := by
  decide +kernel

theorem z10_44 : stripOneZ 10 44 6 6 = true := by
  decide +kernel

theorem z10_45 : stripOneZ 10 45 6 6 = true := by
  decide +kernel

theorem z10_46 : stripOneZ 10 46 6 6 = true := by
  decide +kernel

theorem z10_47 : stripOneZ 10 47 6 6 = true := by
  decide +kernel

theorem z10_48 : stripOneZ 10 48 6 6 = true := by
  decide +kernel

theorem z10_49 : stripOneZ 10 49 6 6 = true := by
  decide +kernel

theorem z10_50 : stripOneZ 10 50 6 6 = true := by
  decide +kernel

theorem z10_51 : stripOneZ 10 51 6 6 = true := by
  decide +kernel

theorem z10_52 : stripOneZ 10 52 6 6 = true := by
  decide +kernel

theorem z10_53 : stripOneZ 10 53 6 6 = true := by
  decide +kernel

theorem z10_54 : stripOneZ 10 54 6 6 = true := by
  decide +kernel

theorem len10 : (stripSubs 10).length = 55 := by decide +kernel

theorem passes10 : StripPassesZ 10 := by
  intro i hi
  rw [len10] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z10_00⟩
  | 1, _ => exact ⟨6, 6, z10_01⟩
  | 2, _ => exact ⟨6, 6, z10_02⟩
  | 3, _ => exact ⟨6, 6, z10_03⟩
  | 4, _ => exact ⟨6, 6, z10_04⟩
  | 5, _ => exact ⟨6, 6, z10_05⟩
  | 6, _ => exact ⟨6, 6, z10_06⟩
  | 7, _ => exact ⟨6, 6, z10_07⟩
  | 8, _ => exact ⟨6, 6, z10_08⟩
  | 9, _ => exact ⟨6, 6, z10_09⟩
  | 10, _ => exact ⟨6, 6, z10_10⟩
  | 11, _ => exact ⟨6, 6, z10_11⟩
  | 12, _ => exact ⟨6, 6, z10_12⟩
  | 13, _ => exact ⟨6, 6, z10_13⟩
  | 14, _ => exact ⟨6, 6, z10_14⟩
  | 15, _ => exact ⟨6, 6, z10_15⟩
  | 16, _ => exact ⟨6, 6, z10_16⟩
  | 17, _ => exact ⟨6, 6, z10_17⟩
  | 18, _ => exact ⟨6, 6, z10_18⟩
  | 19, _ => exact ⟨6, 6, z10_19⟩
  | 20, _ => exact ⟨6, 6, z10_20⟩
  | 21, _ => exact ⟨6, 6, z10_21⟩
  | 22, _ => exact ⟨6, 6, z10_22⟩
  | 23, _ => exact ⟨6, 6, z10_23⟩
  | 24, _ => exact ⟨6, 6, z10_24⟩
  | 25, _ => exact ⟨6, 6, z10_25⟩
  | 26, _ => exact ⟨6, 6, z10_26⟩
  | 27, _ => exact ⟨6, 6, z10_27⟩
  | 28, _ => exact ⟨6, 6, z10_28⟩
  | 29, _ => exact ⟨6, 6, z10_29⟩
  | 30, _ => exact ⟨6, 6, z10_30⟩
  | 31, _ => exact ⟨6, 6, z10_31⟩
  | 32, _ => exact ⟨6, 6, z10_32⟩
  | 33, _ => exact ⟨6, 6, z10_33⟩
  | 34, _ => exact ⟨6, 6, z10_34⟩
  | 35, _ => exact ⟨6, 6, z10_35⟩
  | 36, _ => exact ⟨6, 6, z10_36⟩
  | 37, _ => exact ⟨6, 6, z10_37⟩
  | 38, _ => exact ⟨6, 6, z10_38⟩
  | 39, _ => exact ⟨6, 6, z10_39⟩
  | 40, _ => exact ⟨6, 6, z10_40⟩
  | 41, _ => exact ⟨6, 6, z10_41⟩
  | 42, _ => exact ⟨6, 6, z10_42⟩
  | 43, _ => exact ⟨6, 6, z10_43⟩
  | 44, _ => exact ⟨6, 6, z10_44⟩
  | 45, _ => exact ⟨6, 6, z10_45⟩
  | 46, _ => exact ⟨6, 6, z10_46⟩
  | 47, _ => exact ⟨6, 6, z10_47⟩
  | 48, _ => exact ⟨6, 6, z10_48⟩
  | 49, _ => exact ⟨6, 6, z10_49⟩
  | 50, _ => exact ⟨6, 6, z10_50⟩
  | 51, _ => exact ⟨6, 6, z10_51⟩
  | 52, _ => exact ⟨6, 6, z10_52⟩
  | 53, _ => exact ⟨6, 6, z10_53⟩
  | 54, _ => exact ⟨6, 6, z10_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
