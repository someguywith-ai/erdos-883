import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 6`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z06_00 : stripOneZ 6 0 6 6 = true := by
  decide +kernel

theorem z06_01 : stripOneZ 6 1 6 6 = true := by
  decide +kernel

theorem z06_02 : stripOneZ 6 2 6 6 = true := by
  decide +kernel

theorem z06_03 : stripOneZ 6 3 6 6 = true := by
  decide +kernel

theorem z06_04 : stripOneZ 6 4 6 6 = true := by
  decide +kernel

theorem z06_05 : stripOneZ 6 5 6 6 = true := by
  decide +kernel

theorem z06_06 : stripOneZ 6 6 6 6 = true := by
  decide +kernel

theorem z06_07 : stripOneZ 6 7 6 6 = true := by
  decide +kernel

theorem z06_08 : stripOneZ 6 8 6 6 = true := by
  decide +kernel

theorem z06_09 : stripOneZ 6 9 6 6 = true := by
  decide +kernel

theorem z06_10 : stripOneZ 6 10 6 6 = true := by
  decide +kernel

theorem z06_11 : stripOneZ 6 11 6 6 = true := by
  decide +kernel

theorem z06_12 : stripOneZ 6 12 6 6 = true := by
  decide +kernel

theorem z06_13 : stripOneZ 6 13 6 6 = true := by
  decide +kernel

theorem z06_14 : stripOneZ 6 14 6 6 = true := by
  decide +kernel

theorem z06_15 : stripOneZ 6 15 6 6 = true := by
  decide +kernel

theorem z06_16 : stripOneZ 6 16 6 6 = true := by
  decide +kernel

theorem z06_17 : stripOneZ 6 17 6 6 = true := by
  decide +kernel

theorem z06_18 : stripOneZ 6 18 6 6 = true := by
  decide +kernel

theorem z06_19 : stripOneZ 6 19 6 6 = true := by
  decide +kernel

theorem z06_20 : stripOneZ 6 20 6 6 = true := by
  decide +kernel

theorem z06_21 : stripOneZ 6 21 6 6 = true := by
  decide +kernel

theorem z06_22 : stripOneZ 6 22 6 6 = true := by
  decide +kernel

theorem z06_23 : stripOneZ 6 23 6 6 = true := by
  decide +kernel

theorem z06_24 : stripOneZ 6 24 6 6 = true := by
  decide +kernel

theorem z06_25 : stripOneZ 6 25 6 6 = true := by
  decide +kernel

theorem z06_26 : stripOneZ 6 26 6 6 = true := by
  decide +kernel

theorem z06_27 : stripOneZ 6 27 6 6 = true := by
  decide +kernel

theorem z06_28 : stripOneZ 6 28 6 6 = true := by
  decide +kernel

theorem z06_29 : stripOneZ 6 29 6 6 = true := by
  decide +kernel

theorem z06_30 : stripOneZ 6 30 6 6 = true := by
  decide +kernel

theorem z06_31 : stripOneZ 6 31 6 6 = true := by
  decide +kernel

theorem z06_32 : stripOneZ 6 32 6 6 = true := by
  decide +kernel

theorem z06_33 : stripOneZ 6 33 6 6 = true := by
  decide +kernel

theorem z06_34 : stripOneZ 6 34 6 6 = true := by
  decide +kernel

theorem z06_35 : stripOneZ 6 35 6 6 = true := by
  decide +kernel

theorem z06_36 : stripOneZ 6 36 6 6 = true := by
  decide +kernel

theorem z06_37 : stripOneZ 6 37 6 6 = true := by
  decide +kernel

theorem z06_38 : stripOneZ 6 38 6 6 = true := by
  decide +kernel

theorem z06_39 : stripOneZ 6 39 6 6 = true := by
  decide +kernel

theorem z06_40 : stripOneZ 6 40 6 6 = true := by
  decide +kernel

theorem z06_41 : stripOneZ 6 41 6 6 = true := by
  decide +kernel

theorem z06_42 : stripOneZ 6 42 6 6 = true := by
  decide +kernel

theorem z06_43 : stripOneZ 6 43 6 6 = true := by
  decide +kernel

theorem z06_44 : stripOneZ 6 44 6 6 = true := by
  decide +kernel

theorem z06_45 : stripOneZ 6 45 8 8 = true := by
  decide +kernel

theorem z06_46 : stripOneZ 6 46 6 6 = true := by
  decide +kernel

theorem z06_47 : stripOneZ 6 47 6 6 = true := by
  decide +kernel

theorem z06_48 : stripOneZ 6 48 6 6 = true := by
  decide +kernel

theorem z06_49 : stripOneZ 6 49 6 6 = true := by
  decide +kernel

theorem z06_50 : stripOneZ 6 50 6 6 = true := by
  decide +kernel

theorem z06_51 : stripOneZ 6 51 6 6 = true := by
  decide +kernel

theorem z06_52 : stripOneZ 6 52 6 6 = true := by
  decide +kernel

theorem z06_53 : stripOneZ 6 53 6 6 = true := by
  decide +kernel

theorem z06_54 : stripOneZ 6 54 6 6 = true := by
  decide +kernel

theorem len06 : (stripSubs 6).length = 55 := by decide +kernel

theorem passes06 : StripPassesZ 6 := by
  intro i hi
  rw [len06] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z06_00⟩
  | 1, _ => exact ⟨6, 6, z06_01⟩
  | 2, _ => exact ⟨6, 6, z06_02⟩
  | 3, _ => exact ⟨6, 6, z06_03⟩
  | 4, _ => exact ⟨6, 6, z06_04⟩
  | 5, _ => exact ⟨6, 6, z06_05⟩
  | 6, _ => exact ⟨6, 6, z06_06⟩
  | 7, _ => exact ⟨6, 6, z06_07⟩
  | 8, _ => exact ⟨6, 6, z06_08⟩
  | 9, _ => exact ⟨6, 6, z06_09⟩
  | 10, _ => exact ⟨6, 6, z06_10⟩
  | 11, _ => exact ⟨6, 6, z06_11⟩
  | 12, _ => exact ⟨6, 6, z06_12⟩
  | 13, _ => exact ⟨6, 6, z06_13⟩
  | 14, _ => exact ⟨6, 6, z06_14⟩
  | 15, _ => exact ⟨6, 6, z06_15⟩
  | 16, _ => exact ⟨6, 6, z06_16⟩
  | 17, _ => exact ⟨6, 6, z06_17⟩
  | 18, _ => exact ⟨6, 6, z06_18⟩
  | 19, _ => exact ⟨6, 6, z06_19⟩
  | 20, _ => exact ⟨6, 6, z06_20⟩
  | 21, _ => exact ⟨6, 6, z06_21⟩
  | 22, _ => exact ⟨6, 6, z06_22⟩
  | 23, _ => exact ⟨6, 6, z06_23⟩
  | 24, _ => exact ⟨6, 6, z06_24⟩
  | 25, _ => exact ⟨6, 6, z06_25⟩
  | 26, _ => exact ⟨6, 6, z06_26⟩
  | 27, _ => exact ⟨6, 6, z06_27⟩
  | 28, _ => exact ⟨6, 6, z06_28⟩
  | 29, _ => exact ⟨6, 6, z06_29⟩
  | 30, _ => exact ⟨6, 6, z06_30⟩
  | 31, _ => exact ⟨6, 6, z06_31⟩
  | 32, _ => exact ⟨6, 6, z06_32⟩
  | 33, _ => exact ⟨6, 6, z06_33⟩
  | 34, _ => exact ⟨6, 6, z06_34⟩
  | 35, _ => exact ⟨6, 6, z06_35⟩
  | 36, _ => exact ⟨6, 6, z06_36⟩
  | 37, _ => exact ⟨6, 6, z06_37⟩
  | 38, _ => exact ⟨6, 6, z06_38⟩
  | 39, _ => exact ⟨6, 6, z06_39⟩
  | 40, _ => exact ⟨6, 6, z06_40⟩
  | 41, _ => exact ⟨6, 6, z06_41⟩
  | 42, _ => exact ⟨6, 6, z06_42⟩
  | 43, _ => exact ⟨6, 6, z06_43⟩
  | 44, _ => exact ⟨6, 6, z06_44⟩
  | 45, _ => exact ⟨8, 8, z06_45⟩
  | 46, _ => exact ⟨6, 6, z06_46⟩
  | 47, _ => exact ⟨6, 6, z06_47⟩
  | 48, _ => exact ⟨6, 6, z06_48⟩
  | 49, _ => exact ⟨6, 6, z06_49⟩
  | 50, _ => exact ⟨6, 6, z06_50⟩
  | 51, _ => exact ⟨6, 6, z06_51⟩
  | 52, _ => exact ⟨6, 6, z06_52⟩
  | 53, _ => exact ⟨6, 6, z06_53⟩
  | 54, _ => exact ⟨6, 6, z06_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
