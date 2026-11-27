import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 17`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z17_00 : stripOneZ 17 0 6 6 = true := by
  decide +kernel

theorem z17_01 : stripOneZ 17 1 6 6 = true := by
  decide +kernel

theorem z17_02 : stripOneZ 17 2 6 6 = true := by
  decide +kernel

theorem z17_03 : stripOneZ 17 3 6 6 = true := by
  decide +kernel

theorem z17_04 : stripOneZ 17 4 6 6 = true := by
  decide +kernel

theorem z17_05 : stripOneZ 17 5 6 6 = true := by
  decide +kernel

theorem z17_06 : stripOneZ 17 6 6 6 = true := by
  decide +kernel

theorem z17_07 : stripOneZ 17 7 6 6 = true := by
  decide +kernel

theorem z17_08 : stripOneZ 17 8 6 6 = true := by
  decide +kernel

theorem z17_09 : stripOneZ 17 9 6 6 = true := by
  decide +kernel

theorem z17_10 : stripOneZ 17 10 6 6 = true := by
  decide +kernel

theorem z17_11 : stripOneZ 17 11 6 6 = true := by
  decide +kernel

theorem z17_12 : stripOneZ 17 12 6 6 = true := by
  decide +kernel

theorem z17_13 : stripOneZ 17 13 6 6 = true := by
  decide +kernel

theorem z17_14 : stripOneZ 17 14 6 6 = true := by
  decide +kernel

theorem z17_15 : stripOneZ 17 15 6 6 = true := by
  decide +kernel

theorem z17_16 : stripOneZ 17 16 6 6 = true := by
  decide +kernel

theorem z17_17 : stripOneZ 17 17 6 6 = true := by
  decide +kernel

theorem z17_18 : stripOneZ 17 18 6 6 = true := by
  decide +kernel

theorem z17_19 : stripOneZ 17 19 6 6 = true := by
  decide +kernel

theorem z17_20 : stripOneZ 17 20 6 6 = true := by
  decide +kernel

theorem z17_21 : stripOneZ 17 21 6 6 = true := by
  decide +kernel

theorem z17_22 : stripOneZ 17 22 6 6 = true := by
  decide +kernel

theorem z17_23 : stripOneZ 17 23 6 6 = true := by
  decide +kernel

theorem z17_24 : stripOneZ 17 24 6 6 = true := by
  decide +kernel

theorem z17_25 : stripOneZ 17 25 6 6 = true := by
  decide +kernel

theorem z17_26 : stripOneZ 17 26 6 6 = true := by
  decide +kernel

theorem z17_27 : stripOneZ 17 27 6 6 = true := by
  decide +kernel

theorem z17_28 : stripOneZ 17 28 6 6 = true := by
  decide +kernel

theorem z17_29 : stripOneZ 17 29 6 6 = true := by
  decide +kernel

theorem z17_30 : stripOneZ 17 30 6 6 = true := by
  decide +kernel

theorem z17_31 : stripOneZ 17 31 6 6 = true := by
  decide +kernel

theorem z17_32 : stripOneZ 17 32 6 6 = true := by
  decide +kernel

theorem z17_33 : stripOneZ 17 33 6 6 = true := by
  decide +kernel

theorem z17_34 : stripOneZ 17 34 6 6 = true := by
  decide +kernel

theorem z17_35 : stripOneZ 17 35 6 6 = true := by
  decide +kernel

theorem z17_36 : stripOneZ 17 36 6 6 = true := by
  decide +kernel

theorem z17_37 : stripOneZ 17 37 6 6 = true := by
  decide +kernel

theorem z17_38 : stripOneZ 17 38 6 6 = true := by
  decide +kernel

theorem z17_39 : stripOneZ 17 39 6 6 = true := by
  decide +kernel

theorem z17_40 : stripOneZ 17 40 6 6 = true := by
  decide +kernel

theorem z17_41 : stripOneZ 17 41 6 6 = true := by
  decide +kernel

theorem z17_42 : stripOneZ 17 42 6 6 = true := by
  decide +kernel

theorem z17_43 : stripOneZ 17 43 6 6 = true := by
  decide +kernel

theorem z17_44 : stripOneZ 17 44 6 6 = true := by
  decide +kernel

theorem z17_45 : stripOneZ 17 45 6 6 = true := by
  decide +kernel

theorem z17_46 : stripOneZ 17 46 6 6 = true := by
  decide +kernel

theorem z17_47 : stripOneZ 17 47 6 6 = true := by
  decide +kernel

theorem z17_48 : stripOneZ 17 48 6 6 = true := by
  decide +kernel

theorem z17_49 : stripOneZ 17 49 6 6 = true := by
  decide +kernel

theorem z17_50 : stripOneZ 17 50 6 6 = true := by
  decide +kernel

theorem z17_51 : stripOneZ 17 51 6 6 = true := by
  decide +kernel

theorem z17_52 : stripOneZ 17 52 6 6 = true := by
  decide +kernel

theorem z17_53 : stripOneZ 17 53 6 6 = true := by
  decide +kernel

theorem z17_54 : stripOneZ 17 54 6 6 = true := by
  decide +kernel

theorem len17 : (stripSubs 17).length = 55 := by decide +kernel

theorem passes17 : StripPassesZ 17 := by
  intro i hi
  rw [len17] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z17_00⟩
  | 1, _ => exact ⟨6, 6, z17_01⟩
  | 2, _ => exact ⟨6, 6, z17_02⟩
  | 3, _ => exact ⟨6, 6, z17_03⟩
  | 4, _ => exact ⟨6, 6, z17_04⟩
  | 5, _ => exact ⟨6, 6, z17_05⟩
  | 6, _ => exact ⟨6, 6, z17_06⟩
  | 7, _ => exact ⟨6, 6, z17_07⟩
  | 8, _ => exact ⟨6, 6, z17_08⟩
  | 9, _ => exact ⟨6, 6, z17_09⟩
  | 10, _ => exact ⟨6, 6, z17_10⟩
  | 11, _ => exact ⟨6, 6, z17_11⟩
  | 12, _ => exact ⟨6, 6, z17_12⟩
  | 13, _ => exact ⟨6, 6, z17_13⟩
  | 14, _ => exact ⟨6, 6, z17_14⟩
  | 15, _ => exact ⟨6, 6, z17_15⟩
  | 16, _ => exact ⟨6, 6, z17_16⟩
  | 17, _ => exact ⟨6, 6, z17_17⟩
  | 18, _ => exact ⟨6, 6, z17_18⟩
  | 19, _ => exact ⟨6, 6, z17_19⟩
  | 20, _ => exact ⟨6, 6, z17_20⟩
  | 21, _ => exact ⟨6, 6, z17_21⟩
  | 22, _ => exact ⟨6, 6, z17_22⟩
  | 23, _ => exact ⟨6, 6, z17_23⟩
  | 24, _ => exact ⟨6, 6, z17_24⟩
  | 25, _ => exact ⟨6, 6, z17_25⟩
  | 26, _ => exact ⟨6, 6, z17_26⟩
  | 27, _ => exact ⟨6, 6, z17_27⟩
  | 28, _ => exact ⟨6, 6, z17_28⟩
  | 29, _ => exact ⟨6, 6, z17_29⟩
  | 30, _ => exact ⟨6, 6, z17_30⟩
  | 31, _ => exact ⟨6, 6, z17_31⟩
  | 32, _ => exact ⟨6, 6, z17_32⟩
  | 33, _ => exact ⟨6, 6, z17_33⟩
  | 34, _ => exact ⟨6, 6, z17_34⟩
  | 35, _ => exact ⟨6, 6, z17_35⟩
  | 36, _ => exact ⟨6, 6, z17_36⟩
  | 37, _ => exact ⟨6, 6, z17_37⟩
  | 38, _ => exact ⟨6, 6, z17_38⟩
  | 39, _ => exact ⟨6, 6, z17_39⟩
  | 40, _ => exact ⟨6, 6, z17_40⟩
  | 41, _ => exact ⟨6, 6, z17_41⟩
  | 42, _ => exact ⟨6, 6, z17_42⟩
  | 43, _ => exact ⟨6, 6, z17_43⟩
  | 44, _ => exact ⟨6, 6, z17_44⟩
  | 45, _ => exact ⟨6, 6, z17_45⟩
  | 46, _ => exact ⟨6, 6, z17_46⟩
  | 47, _ => exact ⟨6, 6, z17_47⟩
  | 48, _ => exact ⟨6, 6, z17_48⟩
  | 49, _ => exact ⟨6, 6, z17_49⟩
  | 50, _ => exact ⟨6, 6, z17_50⟩
  | 51, _ => exact ⟨6, 6, z17_51⟩
  | 52, _ => exact ⟨6, 6, z17_52⟩
  | 53, _ => exact ⟨6, 6, z17_53⟩
  | 54, _ => exact ⟨6, 6, z17_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
