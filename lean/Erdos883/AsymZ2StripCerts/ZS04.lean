import Erdos883.AsymZ2StripTop

/-! Strip box `ia = 4`, n ≥ P7 (G2, agents/g2/gen_strip_certs.py). -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.AsymZ2StripCerts

open Erdos883.AsymZ2 Erdos883.Mid

theorem z04_00 : stripOneZ 4 0 6 6 = true := by
  decide +kernel

theorem z04_01 : stripOneZ 4 1 6 6 = true := by
  decide +kernel

theorem z04_02 : stripOneZ 4 2 6 6 = true := by
  decide +kernel

theorem z04_03 : stripOneZ 4 3 6 6 = true := by
  decide +kernel

theorem z04_04 : stripOneZ 4 4 6 6 = true := by
  decide +kernel

theorem z04_05 : stripOneZ 4 5 6 6 = true := by
  decide +kernel

theorem z04_06 : stripOneZ 4 6 6 6 = true := by
  decide +kernel

theorem z04_07 : stripOneZ 4 7 6 6 = true := by
  decide +kernel

theorem z04_08 : stripOneZ 4 8 6 6 = true := by
  decide +kernel

theorem z04_09 : stripOneZ 4 9 6 6 = true := by
  decide +kernel

theorem z04_10 : stripOneZ 4 10 6 6 = true := by
  decide +kernel

theorem z04_11 : stripOneZ 4 11 6 6 = true := by
  decide +kernel

theorem z04_12 : stripOneZ 4 12 6 6 = true := by
  decide +kernel

theorem z04_13 : stripOneZ 4 13 6 6 = true := by
  decide +kernel

theorem z04_14 : stripOneZ 4 14 6 6 = true := by
  decide +kernel

theorem z04_15 : stripOneZ 4 15 6 6 = true := by
  decide +kernel

theorem z04_16 : stripOneZ 4 16 6 6 = true := by
  decide +kernel

theorem z04_17 : stripOneZ 4 17 6 6 = true := by
  decide +kernel

theorem z04_18 : stripOneZ 4 18 6 6 = true := by
  decide +kernel

theorem z04_19 : stripOneZ 4 19 6 6 = true := by
  decide +kernel

theorem z04_20 : stripOneZ 4 20 6 6 = true := by
  decide +kernel

theorem z04_21 : stripOneZ 4 21 6 6 = true := by
  decide +kernel

theorem z04_22 : stripOneZ 4 22 6 6 = true := by
  decide +kernel

theorem z04_23 : stripOneZ 4 23 6 6 = true := by
  decide +kernel

theorem z04_24 : stripOneZ 4 24 6 6 = true := by
  decide +kernel

theorem z04_25 : stripOneZ 4 25 6 6 = true := by
  decide +kernel

theorem z04_26 : stripOneZ 4 26 6 6 = true := by
  decide +kernel

theorem z04_27 : stripOneZ 4 27 6 6 = true := by
  decide +kernel

theorem z04_28 : stripOneZ 4 28 6 6 = true := by
  decide +kernel

theorem z04_29 : stripOneZ 4 29 6 6 = true := by
  decide +kernel

theorem z04_30 : stripOneZ 4 30 6 6 = true := by
  decide +kernel

theorem z04_31 : stripOneZ 4 31 6 6 = true := by
  decide +kernel

theorem z04_32 : stripOneZ 4 32 6 6 = true := by
  decide +kernel

theorem z04_33 : stripOneZ 4 33 6 6 = true := by
  decide +kernel

theorem z04_34 : stripOneZ 4 34 6 6 = true := by
  decide +kernel

theorem z04_35 : stripOneZ 4 35 6 6 = true := by
  decide +kernel

theorem z04_36 : stripOneZ 4 36 6 6 = true := by
  decide +kernel

theorem z04_37 : stripOneZ 4 37 6 6 = true := by
  decide +kernel

theorem z04_38 : stripOneZ 4 38 6 6 = true := by
  decide +kernel

theorem z04_39 : stripOneZ 4 39 6 6 = true := by
  decide +kernel

theorem z04_40 : stripOneZ 4 40 6 6 = true := by
  decide +kernel

theorem z04_41 : stripOneZ 4 41 6 6 = true := by
  decide +kernel

theorem z04_42 : stripOneZ 4 42 6 6 = true := by
  decide +kernel

theorem z04_43 : stripOneZ 4 43 6 6 = true := by
  decide +kernel

theorem z04_44 : stripOneZ 4 44 6 6 = true := by
  decide +kernel

theorem z04_45 : stripOneZ 4 45 6 6 = true := by
  decide +kernel

theorem z04_46 : stripOneZ 4 46 6 6 = true := by
  decide +kernel

theorem z04_47 : stripOneZ 4 47 6 6 = true := by
  decide +kernel

theorem z04_48 : stripOneZ 4 48 6 6 = true := by
  decide +kernel

theorem z04_49 : stripOneZ 4 49 6 6 = true := by
  decide +kernel

theorem z04_50 : stripOneZ 4 50 6 6 = true := by
  decide +kernel

theorem z04_51 : stripOneZ 4 51 6 6 = true := by
  decide +kernel

theorem z04_52 : stripOneZ 4 52 6 6 = true := by
  decide +kernel

theorem z04_53 : stripOneZ 4 53 6 6 = true := by
  decide +kernel

theorem z04_54 : stripOneZ 4 54 6 6 = true := by
  decide +kernel

theorem len04 : (stripSubs 4).length = 55 := by decide +kernel

theorem passes04 : StripPassesZ 4 := by
  intro i hi
  rw [len04] at hi
  match i, hi with
  | 0, _ => exact ⟨6, 6, z04_00⟩
  | 1, _ => exact ⟨6, 6, z04_01⟩
  | 2, _ => exact ⟨6, 6, z04_02⟩
  | 3, _ => exact ⟨6, 6, z04_03⟩
  | 4, _ => exact ⟨6, 6, z04_04⟩
  | 5, _ => exact ⟨6, 6, z04_05⟩
  | 6, _ => exact ⟨6, 6, z04_06⟩
  | 7, _ => exact ⟨6, 6, z04_07⟩
  | 8, _ => exact ⟨6, 6, z04_08⟩
  | 9, _ => exact ⟨6, 6, z04_09⟩
  | 10, _ => exact ⟨6, 6, z04_10⟩
  | 11, _ => exact ⟨6, 6, z04_11⟩
  | 12, _ => exact ⟨6, 6, z04_12⟩
  | 13, _ => exact ⟨6, 6, z04_13⟩
  | 14, _ => exact ⟨6, 6, z04_14⟩
  | 15, _ => exact ⟨6, 6, z04_15⟩
  | 16, _ => exact ⟨6, 6, z04_16⟩
  | 17, _ => exact ⟨6, 6, z04_17⟩
  | 18, _ => exact ⟨6, 6, z04_18⟩
  | 19, _ => exact ⟨6, 6, z04_19⟩
  | 20, _ => exact ⟨6, 6, z04_20⟩
  | 21, _ => exact ⟨6, 6, z04_21⟩
  | 22, _ => exact ⟨6, 6, z04_22⟩
  | 23, _ => exact ⟨6, 6, z04_23⟩
  | 24, _ => exact ⟨6, 6, z04_24⟩
  | 25, _ => exact ⟨6, 6, z04_25⟩
  | 26, _ => exact ⟨6, 6, z04_26⟩
  | 27, _ => exact ⟨6, 6, z04_27⟩
  | 28, _ => exact ⟨6, 6, z04_28⟩
  | 29, _ => exact ⟨6, 6, z04_29⟩
  | 30, _ => exact ⟨6, 6, z04_30⟩
  | 31, _ => exact ⟨6, 6, z04_31⟩
  | 32, _ => exact ⟨6, 6, z04_32⟩
  | 33, _ => exact ⟨6, 6, z04_33⟩
  | 34, _ => exact ⟨6, 6, z04_34⟩
  | 35, _ => exact ⟨6, 6, z04_35⟩
  | 36, _ => exact ⟨6, 6, z04_36⟩
  | 37, _ => exact ⟨6, 6, z04_37⟩
  | 38, _ => exact ⟨6, 6, z04_38⟩
  | 39, _ => exact ⟨6, 6, z04_39⟩
  | 40, _ => exact ⟨6, 6, z04_40⟩
  | 41, _ => exact ⟨6, 6, z04_41⟩
  | 42, _ => exact ⟨6, 6, z04_42⟩
  | 43, _ => exact ⟨6, 6, z04_43⟩
  | 44, _ => exact ⟨6, 6, z04_44⟩
  | 45, _ => exact ⟨6, 6, z04_45⟩
  | 46, _ => exact ⟨6, 6, z04_46⟩
  | 47, _ => exact ⟨6, 6, z04_47⟩
  | 48, _ => exact ⟨6, 6, z04_48⟩
  | 49, _ => exact ⟨6, 6, z04_49⟩
  | 50, _ => exact ⟨6, 6, z04_50⟩
  | 51, _ => exact ⟨6, 6, z04_51⟩
  | 52, _ => exact ⟨6, 6, z04_52⟩
  | 53, _ => exact ⟨6, 6, z04_53⟩
  | 54, _ => exact ⟨6, 6, z04_54⟩
  | k + 55, h => exact absurd h (by omega)

end Erdos883.AsymZ2StripCerts
