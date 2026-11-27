import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 8`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z08_00 : stripOneZ 8 0 6 6 = true := by
  decide +kernel

theorem z08_01 : stripOneZ 8 1 6 6 = true := by
  decide +kernel

theorem z08_02 : stripOneZ 8 2 6 6 = true := by
  decide +kernel

theorem z08_03 : stripOneZ 8 3 6 6 = true := by
  decide +kernel

theorem z08_04 : stripOneZ 8 4 6 6 = true := by
  decide +kernel

theorem z08_05 : stripOneZ 8 5 6 6 = true := by
  decide +kernel

theorem z08_06 : stripOneZ 8 6 6 6 = true := by
  decide +kernel

theorem z08_07 : stripOneZ 8 7 6 6 = true := by
  decide +kernel

theorem z08_08 : stripOneZ 8 8 6 6 = true := by
  decide +kernel

theorem z08_09 : stripOneZ 8 9 6 6 = true := by
  decide +kernel

theorem z08_10 : stripOneZ 8 10 6 6 = true := by
  decide +kernel

theorem z08_11 : stripOneZ 8 11 6 6 = true := by
  decide +kernel

theorem z08_12 : stripOneZ 8 12 6 6 = true := by
  decide +kernel

theorem z08_13 : stripOneZ 8 13 6 6 = true := by
  decide +kernel

theorem z08_14 : stripOneZ 8 14 6 6 = true := by
  decide +kernel

theorem z08_15 : stripOneZ 8 15 6 6 = true := by
  decide +kernel

theorem z08_16 : stripOneZ 8 16 6 6 = true := by
  decide +kernel

theorem z08_17 : stripOneZ 8 17 6 6 = true := by
  decide +kernel

theorem z08_18 : stripOneZ 8 18 6 6 = true := by
  decide +kernel

theorem z08_19 : stripOneZ 8 19 6 6 = true := by
  decide +kernel

theorem z08_20 : stripOneZ 8 20 6 6 = true := by
  decide +kernel

theorem z08_21 : stripOneZ 8 21 6 6 = true := by
  decide +kernel

theorem z08_22 : stripOneZ 8 22 6 6 = true := by
  decide +kernel

theorem z08_23 : stripOneZ 8 23 6 6 = true := by
  decide +kernel

theorem z08_24 : stripOneZ 8 24 6 6 = true := by
  decide +kernel

theorem z08_25 : stripOneZ 8 25 6 6 = true := by
  decide +kernel

theorem z08_26 : stripOneZ 8 26 6 6 = true := by
  decide +kernel

theorem z08_27 : stripOneZ 8 27 6 6 = true := by
  decide +kernel

theorem z08_28 : stripOneZ 8 28 6 6 = true := by
  decide +kernel

theorem z08_29 : stripOneZ 8 29 6 6 = true := by
  decide +kernel

theorem z08_30 : stripOneZ 8 30 6 6 = true := by
  decide +kernel

theorem z08_31 : stripOneZ 8 31 6 6 = true := by
  decide +kernel

theorem z08_32 : stripOneZ 8 32 6 6 = true := by
  decide +kernel

theorem z08_33 : stripOneZ 8 33 6 6 = true := by
  decide +kernel

theorem z08_34 : stripOneZ 8 34 6 6 = true := by
  decide +kernel

theorem z08_35 : stripOneZ 8 35 6 6 = true := by
  decide +kernel

theorem z08_36 : stripOneZ 8 36 6 6 = true := by
  decide +kernel

theorem z08_37 : stripOneZ 8 37 6 6 = true := by
  decide +kernel

theorem z08_38 : stripOneZ 8 38 6 6 = true := by
  decide +kernel

theorem z08_39 : stripOneZ 8 39 6 6 = true := by
  decide +kernel

theorem z08_40 : stripOneZ 8 40 6 6 = true := by
  decide +kernel

theorem z08_41 : stripOneZ 8 41 6 6 = true := by
  decide +kernel

theorem z08_42 : stripOneZ 8 42 6 6 = true := by
  decide +kernel

theorem z08_43 : stripOneZ 8 43 6 6 = true := by
  decide +kernel

theorem z08_44 : stripOneZ 8 44 6 6 = true := by
  decide +kernel

theorem z08_45 : stripOneZ 8 45 6 6 = true := by
  decide +kernel

theorem z08_46 : stripOneZ 8 46 6 6 = true := by
  decide +kernel

theorem z08_47 : stripOneZ 8 47 6 6 = true := by
  decide +kernel

theorem z08_48 : stripOneZ 8 48 6 6 = true := by
  decide +kernel

theorem z08_49 : stripOneZ 8 49 6 6 = true := by
  decide +kernel

theorem z08_50 : stripOneZ 8 50 6 6 = true := by
  decide +kernel

theorem z08_51 : stripOneZ 8 51 6 6 = true := by
  decide +kernel

theorem z08_52 : stripOneZ 8 52 6 6 = true := by
  decide +kernel

theorem z08_53 : stripOneZ 8 53 6 6 = true := by
  decide +kernel

theorem z08_54 : stripOneZ 8 54 6 6 = true := by
  decide +kernel

theorem len08 : (stripSubs 8).length = 55 := by decide +kernel

theorem passes08 : StripPassesZ 8 := by
  intro i hi
  rw [len08] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z08_00⟩
  | 1, _ => exact ⟨6, 6, z08_01⟩
  | 2, _ => exact ⟨6, 6, z08_02⟩
  | 3, _ => exact ⟨6, 6, z08_03⟩
  | 4, _ => exact ⟨6, 6, z08_04⟩
  | 5, _ => exact ⟨6, 6, z08_05⟩
  | 6, _ => exact ⟨6, 6, z08_06⟩
  | 7, _ => exact ⟨6, 6, z08_07⟩
  | 8, _ => exact ⟨6, 6, z08_08⟩
  | 9, _ => exact ⟨6, 6, z08_09⟩
  | 10, _ => exact ⟨6, 6, z08_10⟩
  | 11, _ => exact ⟨6, 6, z08_11⟩
  | 12, _ => exact ⟨6, 6, z08_12⟩
  | 13, _ => exact ⟨6, 6, z08_13⟩
  | 14, _ => exact ⟨6, 6, z08_14⟩
  | 15, _ => exact ⟨6, 6, z08_15⟩
  | 16, _ => exact ⟨6, 6, z08_16⟩
  | 17, _ => exact ⟨6, 6, z08_17⟩
  | 18, _ => exact ⟨6, 6, z08_18⟩
  | 19, _ => exact ⟨6, 6, z08_19⟩
  | 20, _ => exact ⟨6, 6, z08_20⟩
  | 21, _ => exact ⟨6, 6, z08_21⟩
  | 22, _ => exact ⟨6, 6, z08_22⟩
  | 23, _ => exact ⟨6, 6, z08_23⟩
  | 24, _ => exact ⟨6, 6, z08_24⟩
  | 25, _ => exact ⟨6, 6, z08_25⟩
  | 26, _ => exact ⟨6, 6, z08_26⟩
  | 27, _ => exact ⟨6, 6, z08_27⟩
  | 28, _ => exact ⟨6, 6, z08_28⟩
  | 29, _ => exact ⟨6, 6, z08_29⟩
  | 30, _ => exact ⟨6, 6, z08_30⟩
  | 31, _ => exact ⟨6, 6, z08_31⟩
  | 32, _ => exact ⟨6, 6, z08_32⟩
  | 33, _ => exact ⟨6, 6, z08_33⟩
  | 34, _ => exact ⟨6, 6, z08_34⟩
  | 35, _ => exact ⟨6, 6, z08_35⟩
  | 36, _ => exact ⟨6, 6, z08_36⟩
  | 37, _ => exact ⟨6, 6, z08_37⟩
  | 38, _ => exact ⟨6, 6, z08_38⟩
  | 39, _ => exact ⟨6, 6, z08_39⟩
  | 40, _ => exact ⟨6, 6, z08_40⟩
  | 41, _ => exact ⟨6, 6, z08_41⟩
  | 42, _ => exact ⟨6, 6, z08_42⟩
  | 43, _ => exact ⟨6, 6, z08_43⟩
  | 44, _ => exact ⟨6, 6, z08_44⟩
  | 45, _ => exact ⟨6, 6, z08_45⟩
  | 46, _ => exact ⟨6, 6, z08_46⟩
  | 47, _ => exact ⟨6, 6, z08_47⟩
  | 48, _ => exact ⟨6, 6, z08_48⟩
  | 49, _ => exact ⟨6, 6, z08_49⟩
  | 50, _ => exact ⟨6, 6, z08_50⟩
  | 51, _ => exact ⟨6, 6, z08_51⟩
  | 52, _ => exact ⟨6, 6, z08_52⟩
  | 53, _ => exact ⟨6, 6, z08_53⟩
  | 54, _ => exact ⟨6, 6, z08_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
