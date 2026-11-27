import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 5`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z05_00 : stripOneZ 5 0 6 6 = true := by
  decide +kernel

theorem z05_01 : stripOneZ 5 1 6 6 = true := by
  decide +kernel

theorem z05_02 : stripOneZ 5 2 6 6 = true := by
  decide +kernel

theorem z05_03 : stripOneZ 5 3 6 6 = true := by
  decide +kernel

theorem z05_04 : stripOneZ 5 4 6 6 = true := by
  decide +kernel

theorem z05_05 : stripOneZ 5 5 6 6 = true := by
  decide +kernel

theorem z05_06 : stripOneZ 5 6 6 6 = true := by
  decide +kernel

theorem z05_07 : stripOneZ 5 7 6 6 = true := by
  decide +kernel

theorem z05_08 : stripOneZ 5 8 6 6 = true := by
  decide +kernel

theorem z05_09 : stripOneZ 5 9 6 6 = true := by
  decide +kernel

theorem z05_10 : stripOneZ 5 10 6 6 = true := by
  decide +kernel

theorem z05_11 : stripOneZ 5 11 6 6 = true := by
  decide +kernel

theorem z05_12 : stripOneZ 5 12 6 6 = true := by
  decide +kernel

theorem z05_13 : stripOneZ 5 13 6 6 = true := by
  decide +kernel

theorem z05_14 : stripOneZ 5 14 6 6 = true := by
  decide +kernel

theorem z05_15 : stripOneZ 5 15 6 6 = true := by
  decide +kernel

theorem z05_16 : stripOneZ 5 16 6 6 = true := by
  decide +kernel

theorem z05_17 : stripOneZ 5 17 6 6 = true := by
  decide +kernel

theorem z05_18 : stripOneZ 5 18 6 6 = true := by
  decide +kernel

theorem z05_19 : stripOneZ 5 19 6 6 = true := by
  decide +kernel

theorem z05_20 : stripOneZ 5 20 6 6 = true := by
  decide +kernel

theorem z05_21 : stripOneZ 5 21 6 6 = true := by
  decide +kernel

theorem z05_22 : stripOneZ 5 22 6 6 = true := by
  decide +kernel

theorem z05_23 : stripOneZ 5 23 6 6 = true := by
  decide +kernel

theorem z05_24 : stripOneZ 5 24 6 6 = true := by
  decide +kernel

theorem z05_25 : stripOneZ 5 25 6 6 = true := by
  decide +kernel

theorem z05_26 : stripOneZ 5 26 6 6 = true := by
  decide +kernel

theorem z05_27 : stripOneZ 5 27 6 6 = true := by
  decide +kernel

theorem z05_28 : stripOneZ 5 28 6 6 = true := by
  decide +kernel

theorem z05_29 : stripOneZ 5 29 6 6 = true := by
  decide +kernel

theorem z05_30 : stripOneZ 5 30 6 6 = true := by
  decide +kernel

theorem z05_31 : stripOneZ 5 31 6 6 = true := by
  decide +kernel

theorem z05_32 : stripOneZ 5 32 6 6 = true := by
  decide +kernel

theorem z05_33 : stripOneZ 5 33 6 6 = true := by
  decide +kernel

theorem z05_34 : stripOneZ 5 34 6 6 = true := by
  decide +kernel

theorem z05_35 : stripOneZ 5 35 6 6 = true := by
  decide +kernel

theorem z05_36 : stripOneZ 5 36 6 6 = true := by
  decide +kernel

theorem z05_37 : stripOneZ 5 37 6 6 = true := by
  decide +kernel

theorem z05_38 : stripOneZ 5 38 6 6 = true := by
  decide +kernel

theorem z05_39 : stripOneZ 5 39 6 6 = true := by
  decide +kernel

theorem z05_40 : stripOneZ 5 40 6 6 = true := by
  decide +kernel

theorem z05_41 : stripOneZ 5 41 6 6 = true := by
  decide +kernel

theorem z05_42 : stripOneZ 5 42 6 6 = true := by
  decide +kernel

theorem z05_43 : stripOneZ 5 43 6 6 = true := by
  decide +kernel

theorem z05_44 : stripOneZ 5 44 6 6 = true := by
  decide +kernel

theorem z05_45 : stripOneZ 5 45 6 6 = true := by
  decide +kernel

theorem z05_46 : stripOneZ 5 46 6 6 = true := by
  decide +kernel

theorem z05_47 : stripOneZ 5 47 6 6 = true := by
  decide +kernel

theorem z05_48 : stripOneZ 5 48 6 6 = true := by
  decide +kernel

theorem z05_49 : stripOneZ 5 49 6 6 = true := by
  decide +kernel

theorem z05_50 : stripOneZ 5 50 6 6 = true := by
  decide +kernel

theorem z05_51 : stripOneZ 5 51 6 6 = true := by
  decide +kernel

theorem z05_52 : stripOneZ 5 52 6 6 = true := by
  decide +kernel

theorem z05_53 : stripOneZ 5 53 6 6 = true := by
  decide +kernel

theorem z05_54 : stripOneZ 5 54 6 6 = true := by
  decide +kernel

theorem len05 : (stripSubs 5).length = 55 := by decide +kernel

theorem passes05 : StripPassesZ 5 := by
  intro i hi
  rw [len05] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z05_00⟩
  | 1, _ => exact ⟨6, 6, z05_01⟩
  | 2, _ => exact ⟨6, 6, z05_02⟩
  | 3, _ => exact ⟨6, 6, z05_03⟩
  | 4, _ => exact ⟨6, 6, z05_04⟩
  | 5, _ => exact ⟨6, 6, z05_05⟩
  | 6, _ => exact ⟨6, 6, z05_06⟩
  | 7, _ => exact ⟨6, 6, z05_07⟩
  | 8, _ => exact ⟨6, 6, z05_08⟩
  | 9, _ => exact ⟨6, 6, z05_09⟩
  | 10, _ => exact ⟨6, 6, z05_10⟩
  | 11, _ => exact ⟨6, 6, z05_11⟩
  | 12, _ => exact ⟨6, 6, z05_12⟩
  | 13, _ => exact ⟨6, 6, z05_13⟩
  | 14, _ => exact ⟨6, 6, z05_14⟩
  | 15, _ => exact ⟨6, 6, z05_15⟩
  | 16, _ => exact ⟨6, 6, z05_16⟩
  | 17, _ => exact ⟨6, 6, z05_17⟩
  | 18, _ => exact ⟨6, 6, z05_18⟩
  | 19, _ => exact ⟨6, 6, z05_19⟩
  | 20, _ => exact ⟨6, 6, z05_20⟩
  | 21, _ => exact ⟨6, 6, z05_21⟩
  | 22, _ => exact ⟨6, 6, z05_22⟩
  | 23, _ => exact ⟨6, 6, z05_23⟩
  | 24, _ => exact ⟨6, 6, z05_24⟩
  | 25, _ => exact ⟨6, 6, z05_25⟩
  | 26, _ => exact ⟨6, 6, z05_26⟩
  | 27, _ => exact ⟨6, 6, z05_27⟩
  | 28, _ => exact ⟨6, 6, z05_28⟩
  | 29, _ => exact ⟨6, 6, z05_29⟩
  | 30, _ => exact ⟨6, 6, z05_30⟩
  | 31, _ => exact ⟨6, 6, z05_31⟩
  | 32, _ => exact ⟨6, 6, z05_32⟩
  | 33, _ => exact ⟨6, 6, z05_33⟩
  | 34, _ => exact ⟨6, 6, z05_34⟩
  | 35, _ => exact ⟨6, 6, z05_35⟩
  | 36, _ => exact ⟨6, 6, z05_36⟩
  | 37, _ => exact ⟨6, 6, z05_37⟩
  | 38, _ => exact ⟨6, 6, z05_38⟩
  | 39, _ => exact ⟨6, 6, z05_39⟩
  | 40, _ => exact ⟨6, 6, z05_40⟩
  | 41, _ => exact ⟨6, 6, z05_41⟩
  | 42, _ => exact ⟨6, 6, z05_42⟩
  | 43, _ => exact ⟨6, 6, z05_43⟩
  | 44, _ => exact ⟨6, 6, z05_44⟩
  | 45, _ => exact ⟨6, 6, z05_45⟩
  | 46, _ => exact ⟨6, 6, z05_46⟩
  | 47, _ => exact ⟨6, 6, z05_47⟩
  | 48, _ => exact ⟨6, 6, z05_48⟩
  | 49, _ => exact ⟨6, 6, z05_49⟩
  | 50, _ => exact ⟨6, 6, z05_50⟩
  | 51, _ => exact ⟨6, 6, z05_51⟩
  | 52, _ => exact ⟨6, 6, z05_52⟩
  | 53, _ => exact ⟨6, 6, z05_53⟩
  | 54, _ => exact ⟨6, 6, z05_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
