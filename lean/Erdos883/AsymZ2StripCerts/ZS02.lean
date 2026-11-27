import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 2`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z02_00 : stripOneZ 2 0 6 6 = true := by
  decide +kernel

theorem z02_01 : stripOneZ 2 1 6 6 = true := by
  decide +kernel

theorem z02_02 : stripOneZ 2 2 6 6 = true := by
  decide +kernel

theorem z02_03 : stripOneZ 2 3 6 6 = true := by
  decide +kernel

theorem z02_04 : stripOneZ 2 4 6 6 = true := by
  decide +kernel

theorem z02_05 : stripOneZ 2 5 6 6 = true := by
  decide +kernel

theorem z02_06 : stripOneZ 2 6 6 6 = true := by
  decide +kernel

theorem z02_07 : stripOneZ 2 7 6 6 = true := by
  decide +kernel

theorem z02_08 : stripOneZ 2 8 6 6 = true := by
  decide +kernel

theorem z02_09 : stripOneZ 2 9 6 6 = true := by
  decide +kernel

theorem z02_10 : stripOneZ 2 10 6 6 = true := by
  decide +kernel

theorem z02_11 : stripOneZ 2 11 6 6 = true := by
  decide +kernel

theorem z02_12 : stripOneZ 2 12 6 6 = true := by
  decide +kernel

theorem z02_13 : stripOneZ 2 13 6 6 = true := by
  decide +kernel

theorem z02_14 : stripOneZ 2 14 6 6 = true := by
  decide +kernel

theorem z02_15 : stripOneZ 2 15 6 6 = true := by
  decide +kernel

theorem z02_16 : stripOneZ 2 16 6 6 = true := by
  decide +kernel

theorem z02_17 : stripOneZ 2 17 6 6 = true := by
  decide +kernel

theorem z02_18 : stripOneZ 2 18 6 6 = true := by
  decide +kernel

theorem z02_19 : stripOneZ 2 19 6 6 = true := by
  decide +kernel

theorem z02_20 : stripOneZ 2 20 6 6 = true := by
  decide +kernel

theorem z02_21 : stripOneZ 2 21 6 6 = true := by
  decide +kernel

theorem z02_22 : stripOneZ 2 22 6 6 = true := by
  decide +kernel

theorem z02_23 : stripOneZ 2 23 6 6 = true := by
  decide +kernel

theorem z02_24 : stripOneZ 2 24 6 6 = true := by
  decide +kernel

theorem z02_25 : stripOneZ 2 25 6 6 = true := by
  decide +kernel

theorem z02_26 : stripOneZ 2 26 6 6 = true := by
  decide +kernel

theorem z02_27 : stripOneZ 2 27 6 6 = true := by
  decide +kernel

theorem z02_28 : stripOneZ 2 28 6 6 = true := by
  decide +kernel

theorem z02_29 : stripOneZ 2 29 6 6 = true := by
  decide +kernel

theorem z02_30 : stripOneZ 2 30 6 6 = true := by
  decide +kernel

theorem z02_31 : stripOneZ 2 31 6 6 = true := by
  decide +kernel

theorem z02_32 : stripOneZ 2 32 6 6 = true := by
  decide +kernel

theorem z02_33 : stripOneZ 2 33 6 6 = true := by
  decide +kernel

theorem z02_34 : stripOneZ 2 34 6 6 = true := by
  decide +kernel

theorem z02_35 : stripOneZ 2 35 6 6 = true := by
  decide +kernel

theorem z02_36 : stripOneZ 2 36 6 6 = true := by
  decide +kernel

theorem z02_37 : stripOneZ 2 37 6 6 = true := by
  decide +kernel

theorem z02_38 : stripOneZ 2 38 6 6 = true := by
  decide +kernel

theorem z02_39 : stripOneZ 2 39 6 6 = true := by
  decide +kernel

theorem z02_40 : stripOneZ 2 40 6 6 = true := by
  decide +kernel

theorem z02_41 : stripOneZ 2 41 6 6 = true := by
  decide +kernel

theorem z02_42 : stripOneZ 2 42 6 6 = true := by
  decide +kernel

theorem z02_43 : stripOneZ 2 43 6 6 = true := by
  decide +kernel

theorem z02_44 : stripOneZ 2 44 6 6 = true := by
  decide +kernel

theorem z02_45 : stripOneZ 2 45 6 6 = true := by
  decide +kernel

theorem z02_46 : stripOneZ 2 46 6 6 = true := by
  decide +kernel

theorem z02_47 : stripOneZ 2 47 6 6 = true := by
  decide +kernel

theorem z02_48 : stripOneZ 2 48 6 6 = true := by
  decide +kernel

theorem z02_49 : stripOneZ 2 49 6 6 = true := by
  decide +kernel

theorem z02_50 : stripOneZ 2 50 6 6 = true := by
  decide +kernel

theorem z02_51 : stripOneZ 2 51 6 6 = true := by
  decide +kernel

theorem z02_52 : stripOneZ 2 52 6 6 = true := by
  decide +kernel

theorem z02_53 : stripOneZ 2 53 6 6 = true := by
  decide +kernel

theorem z02_54 : stripOneZ 2 54 6 6 = true := by
  decide +kernel

theorem len02 : (stripSubs 2).length = 55 := by decide +kernel

theorem passes02 : StripPassesZ 2 := by
  intro i hi
  rw [len02] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z02_00⟩
  | 1, _ => exact ⟨6, 6, z02_01⟩
  | 2, _ => exact ⟨6, 6, z02_02⟩
  | 3, _ => exact ⟨6, 6, z02_03⟩
  | 4, _ => exact ⟨6, 6, z02_04⟩
  | 5, _ => exact ⟨6, 6, z02_05⟩
  | 6, _ => exact ⟨6, 6, z02_06⟩
  | 7, _ => exact ⟨6, 6, z02_07⟩
  | 8, _ => exact ⟨6, 6, z02_08⟩
  | 9, _ => exact ⟨6, 6, z02_09⟩
  | 10, _ => exact ⟨6, 6, z02_10⟩
  | 11, _ => exact ⟨6, 6, z02_11⟩
  | 12, _ => exact ⟨6, 6, z02_12⟩
  | 13, _ => exact ⟨6, 6, z02_13⟩
  | 14, _ => exact ⟨6, 6, z02_14⟩
  | 15, _ => exact ⟨6, 6, z02_15⟩
  | 16, _ => exact ⟨6, 6, z02_16⟩
  | 17, _ => exact ⟨6, 6, z02_17⟩
  | 18, _ => exact ⟨6, 6, z02_18⟩
  | 19, _ => exact ⟨6, 6, z02_19⟩
  | 20, _ => exact ⟨6, 6, z02_20⟩
  | 21, _ => exact ⟨6, 6, z02_21⟩
  | 22, _ => exact ⟨6, 6, z02_22⟩
  | 23, _ => exact ⟨6, 6, z02_23⟩
  | 24, _ => exact ⟨6, 6, z02_24⟩
  | 25, _ => exact ⟨6, 6, z02_25⟩
  | 26, _ => exact ⟨6, 6, z02_26⟩
  | 27, _ => exact ⟨6, 6, z02_27⟩
  | 28, _ => exact ⟨6, 6, z02_28⟩
  | 29, _ => exact ⟨6, 6, z02_29⟩
  | 30, _ => exact ⟨6, 6, z02_30⟩
  | 31, _ => exact ⟨6, 6, z02_31⟩
  | 32, _ => exact ⟨6, 6, z02_32⟩
  | 33, _ => exact ⟨6, 6, z02_33⟩
  | 34, _ => exact ⟨6, 6, z02_34⟩
  | 35, _ => exact ⟨6, 6, z02_35⟩
  | 36, _ => exact ⟨6, 6, z02_36⟩
  | 37, _ => exact ⟨6, 6, z02_37⟩
  | 38, _ => exact ⟨6, 6, z02_38⟩
  | 39, _ => exact ⟨6, 6, z02_39⟩
  | 40, _ => exact ⟨6, 6, z02_40⟩
  | 41, _ => exact ⟨6, 6, z02_41⟩
  | 42, _ => exact ⟨6, 6, z02_42⟩
  | 43, _ => exact ⟨6, 6, z02_43⟩
  | 44, _ => exact ⟨6, 6, z02_44⟩
  | 45, _ => exact ⟨6, 6, z02_45⟩
  | 46, _ => exact ⟨6, 6, z02_46⟩
  | 47, _ => exact ⟨6, 6, z02_47⟩
  | 48, _ => exact ⟨6, 6, z02_48⟩
  | 49, _ => exact ⟨6, 6, z02_49⟩
  | 50, _ => exact ⟨6, 6, z02_50⟩
  | 51, _ => exact ⟨6, 6, z02_51⟩
  | 52, _ => exact ⟨6, 6, z02_52⟩
  | 53, _ => exact ⟨6, 6, z02_53⟩
  | 54, _ => exact ⟨6, 6, z02_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
