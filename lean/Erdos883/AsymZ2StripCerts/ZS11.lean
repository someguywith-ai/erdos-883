import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 11`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z11_00 : stripOneZ 11 0 6 6 = true := by
  decide +kernel

theorem z11_01 : stripOneZ 11 1 6 6 = true := by
  decide +kernel

theorem z11_02 : stripOneZ 11 2 6 6 = true := by
  decide +kernel

theorem z11_03 : stripOneZ 11 3 6 6 = true := by
  decide +kernel

theorem z11_04 : stripOneZ 11 4 6 6 = true := by
  decide +kernel

theorem z11_05 : stripOneZ 11 5 6 6 = true := by
  decide +kernel

theorem z11_06 : stripOneZ 11 6 6 6 = true := by
  decide +kernel

theorem z11_07 : stripOneZ 11 7 6 6 = true := by
  decide +kernel

theorem z11_08 : stripOneZ 11 8 6 6 = true := by
  decide +kernel

theorem z11_09 : stripOneZ 11 9 6 6 = true := by
  decide +kernel

theorem z11_10 : stripOneZ 11 10 6 6 = true := by
  decide +kernel

theorem z11_11 : stripOneZ 11 11 6 6 = true := by
  decide +kernel

theorem z11_12 : stripOneZ 11 12 6 6 = true := by
  decide +kernel

theorem z11_13 : stripOneZ 11 13 6 6 = true := by
  decide +kernel

theorem z11_14 : stripOneZ 11 14 6 6 = true := by
  decide +kernel

theorem z11_15 : stripOneZ 11 15 6 6 = true := by
  decide +kernel

theorem z11_16 : stripOneZ 11 16 6 6 = true := by
  decide +kernel

theorem z11_17 : stripOneZ 11 17 6 6 = true := by
  decide +kernel

theorem z11_18 : stripOneZ 11 18 6 6 = true := by
  decide +kernel

theorem z11_19 : stripOneZ 11 19 6 6 = true := by
  decide +kernel

theorem z11_20 : stripOneZ 11 20 6 6 = true := by
  decide +kernel

theorem z11_21 : stripOneZ 11 21 6 6 = true := by
  decide +kernel

theorem z11_22 : stripOneZ 11 22 6 6 = true := by
  decide +kernel

theorem z11_23 : stripOneZ 11 23 6 6 = true := by
  decide +kernel

theorem z11_24 : stripOneZ 11 24 6 6 = true := by
  decide +kernel

theorem z11_25 : stripOneZ 11 25 6 6 = true := by
  decide +kernel

theorem z11_26 : stripOneZ 11 26 6 6 = true := by
  decide +kernel

theorem z11_27 : stripOneZ 11 27 6 6 = true := by
  decide +kernel

theorem z11_28 : stripOneZ 11 28 6 6 = true := by
  decide +kernel

theorem z11_29 : stripOneZ 11 29 6 6 = true := by
  decide +kernel

theorem z11_30 : stripOneZ 11 30 6 6 = true := by
  decide +kernel

theorem z11_31 : stripOneZ 11 31 6 6 = true := by
  decide +kernel

theorem z11_32 : stripOneZ 11 32 6 6 = true := by
  decide +kernel

theorem z11_33 : stripOneZ 11 33 6 6 = true := by
  decide +kernel

theorem z11_34 : stripOneZ 11 34 6 6 = true := by
  decide +kernel

theorem z11_35 : stripOneZ 11 35 6 6 = true := by
  decide +kernel

theorem z11_36 : stripOneZ 11 36 6 6 = true := by
  decide +kernel

theorem z11_37 : stripOneZ 11 37 6 6 = true := by
  decide +kernel

theorem z11_38 : stripOneZ 11 38 6 6 = true := by
  decide +kernel

theorem z11_39 : stripOneZ 11 39 6 6 = true := by
  decide +kernel

theorem z11_40 : stripOneZ 11 40 6 6 = true := by
  decide +kernel

theorem z11_41 : stripOneZ 11 41 6 6 = true := by
  decide +kernel

theorem z11_42 : stripOneZ 11 42 6 6 = true := by
  decide +kernel

theorem z11_43 : stripOneZ 11 43 6 6 = true := by
  decide +kernel

theorem z11_44 : stripOneZ 11 44 6 6 = true := by
  decide +kernel

theorem z11_45 : stripOneZ 11 45 6 6 = true := by
  decide +kernel

theorem z11_46 : stripOneZ 11 46 6 6 = true := by
  decide +kernel

theorem z11_47 : stripOneZ 11 47 6 6 = true := by
  decide +kernel

theorem z11_48 : stripOneZ 11 48 6 6 = true := by
  decide +kernel

theorem z11_49 : stripOneZ 11 49 6 6 = true := by
  decide +kernel

theorem z11_50 : stripOneZ 11 50 6 6 = true := by
  decide +kernel

theorem z11_51 : stripOneZ 11 51 6 6 = true := by
  decide +kernel

theorem z11_52 : stripOneZ 11 52 6 6 = true := by
  decide +kernel

theorem z11_53 : stripOneZ 11 53 6 6 = true := by
  decide +kernel

theorem z11_54 : stripOneZ 11 54 6 6 = true := by
  decide +kernel

theorem len11 : (stripSubs 11).length = 55 := by decide +kernel

theorem passes11 : StripPassesZ 11 := by
  intro i hi
  rw [len11] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z11_00⟩
  | 1, _ => exact ⟨6, 6, z11_01⟩
  | 2, _ => exact ⟨6, 6, z11_02⟩
  | 3, _ => exact ⟨6, 6, z11_03⟩
  | 4, _ => exact ⟨6, 6, z11_04⟩
  | 5, _ => exact ⟨6, 6, z11_05⟩
  | 6, _ => exact ⟨6, 6, z11_06⟩
  | 7, _ => exact ⟨6, 6, z11_07⟩
  | 8, _ => exact ⟨6, 6, z11_08⟩
  | 9, _ => exact ⟨6, 6, z11_09⟩
  | 10, _ => exact ⟨6, 6, z11_10⟩
  | 11, _ => exact ⟨6, 6, z11_11⟩
  | 12, _ => exact ⟨6, 6, z11_12⟩
  | 13, _ => exact ⟨6, 6, z11_13⟩
  | 14, _ => exact ⟨6, 6, z11_14⟩
  | 15, _ => exact ⟨6, 6, z11_15⟩
  | 16, _ => exact ⟨6, 6, z11_16⟩
  | 17, _ => exact ⟨6, 6, z11_17⟩
  | 18, _ => exact ⟨6, 6, z11_18⟩
  | 19, _ => exact ⟨6, 6, z11_19⟩
  | 20, _ => exact ⟨6, 6, z11_20⟩
  | 21, _ => exact ⟨6, 6, z11_21⟩
  | 22, _ => exact ⟨6, 6, z11_22⟩
  | 23, _ => exact ⟨6, 6, z11_23⟩
  | 24, _ => exact ⟨6, 6, z11_24⟩
  | 25, _ => exact ⟨6, 6, z11_25⟩
  | 26, _ => exact ⟨6, 6, z11_26⟩
  | 27, _ => exact ⟨6, 6, z11_27⟩
  | 28, _ => exact ⟨6, 6, z11_28⟩
  | 29, _ => exact ⟨6, 6, z11_29⟩
  | 30, _ => exact ⟨6, 6, z11_30⟩
  | 31, _ => exact ⟨6, 6, z11_31⟩
  | 32, _ => exact ⟨6, 6, z11_32⟩
  | 33, _ => exact ⟨6, 6, z11_33⟩
  | 34, _ => exact ⟨6, 6, z11_34⟩
  | 35, _ => exact ⟨6, 6, z11_35⟩
  | 36, _ => exact ⟨6, 6, z11_36⟩
  | 37, _ => exact ⟨6, 6, z11_37⟩
  | 38, _ => exact ⟨6, 6, z11_38⟩
  | 39, _ => exact ⟨6, 6, z11_39⟩
  | 40, _ => exact ⟨6, 6, z11_40⟩
  | 41, _ => exact ⟨6, 6, z11_41⟩
  | 42, _ => exact ⟨6, 6, z11_42⟩
  | 43, _ => exact ⟨6, 6, z11_43⟩
  | 44, _ => exact ⟨6, 6, z11_44⟩
  | 45, _ => exact ⟨6, 6, z11_45⟩
  | 46, _ => exact ⟨6, 6, z11_46⟩
  | 47, _ => exact ⟨6, 6, z11_47⟩
  | 48, _ => exact ⟨6, 6, z11_48⟩
  | 49, _ => exact ⟨6, 6, z11_49⟩
  | 50, _ => exact ⟨6, 6, z11_50⟩
  | 51, _ => exact ⟨6, 6, z11_51⟩
  | 52, _ => exact ⟨6, 6, z11_52⟩
  | 53, _ => exact ⟨6, 6, z11_53⟩
  | 54, _ => exact ⟨6, 6, z11_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
