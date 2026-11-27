import Erdos883.MidCerts.I25000

/-! Strip box `(16, 16, 19)` on `[25000, 33648]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid

theorem t16_00 : stripOne I mdl 16 0 12 12 = true := by
  decide +kernel

theorem t16_01 : stripOne I mdl 16 1 12 12 = true := by
  decide +kernel

theorem t16_02 : stripOne I mdl 16 2 12 12 = true := by
  decide +kernel

theorem t16_03 : stripOne I mdl 16 3 12 12 = true := by
  decide +kernel

theorem t16_04 : stripOne I mdl 16 4 12 12 = true := by
  decide +kernel

theorem t16_05 : stripOne I mdl 16 5 12 12 = true := by
  decide +kernel

theorem t16_06 : stripOne I mdl 16 6 12 12 = true := by
  decide +kernel

theorem t16_07 : stripOne I mdl 16 7 12 12 = true := by
  decide +kernel

theorem t16_08 : stripOne I mdl 16 8 12 12 = true := by
  decide +kernel

theorem t16_09 : stripOne I mdl 16 9 12 12 = true := by
  decide +kernel

theorem t16_10 : stripOne I mdl 16 10 12 12 = true := by
  decide +kernel

theorem t16_11 : stripOne I mdl 16 11 12 12 = true := by
  decide +kernel

theorem t16_12 : stripOne I mdl 16 12 12 12 = true := by
  decide +kernel

theorem t16_13 : stripOne I mdl 16 13 12 12 = true := by
  decide +kernel

theorem t16_14 : stripOne I mdl 16 14 12 12 = true := by
  decide +kernel

theorem t16_15 : stripOne I mdl 16 15 12 12 = true := by
  decide +kernel

theorem t16_16 : stripOne I mdl 16 16 12 12 = true := by
  decide +kernel

theorem t16_17 : stripOne I mdl 16 17 12 12 = true := by
  decide +kernel

theorem t16_18 : stripOne I mdl 16 18 12 12 = true := by
  decide +kernel

theorem t16_19 : stripOne I mdl 16 19 12 12 = true := by
  decide +kernel

theorem t16_20 : stripOne I mdl 16 20 12 12 = true := by
  decide +kernel

theorem t16_21 : stripOne I mdl 16 21 12 12 = true := by
  decide +kernel

theorem t16_22 : stripOne I mdl 16 22 12 12 = true := by
  decide +kernel

theorem t16_23 : stripOne I mdl 16 23 12 12 = true := by
  decide +kernel

theorem t16_24 : stripOne I mdl 16 24 12 12 = true := by
  decide +kernel

theorem t16_25 : stripOne I mdl 16 25 12 12 = true := by
  decide +kernel

theorem t16_26 : stripOne I mdl 16 26 12 12 = true := by
  decide +kernel

theorem t16_27 : stripOne I mdl 16 27 12 12 = true := by
  decide +kernel

theorem t16_28 : stripOne I mdl 16 28 12 12 = true := by
  decide +kernel

theorem t16_29 : stripOne I mdl 16 29 12 12 = true := by
  decide +kernel

theorem t16_30 : stripOne I mdl 16 30 12 12 = true := by
  decide +kernel

theorem t16_31 : stripOne I mdl 16 31 12 12 = true := by
  decide +kernel

theorem t16_32 : stripOne I mdl 16 32 12 12 = true := by
  decide +kernel

theorem t16_33 : stripOne I mdl 16 33 12 12 = true := by
  decide +kernel

theorem t16_34 : stripOne I mdl 16 34 12 12 = true := by
  decide +kernel

theorem t16_35 : stripOne I mdl 16 35 12 12 = true := by
  decide +kernel

theorem t16_36 : stripOne I mdl 16 36 12 12 = true := by
  decide +kernel

theorem t16_37 : stripOne I mdl 16 37 12 12 = true := by
  decide +kernel

theorem t16_38 : stripOne I mdl 16 38 12 12 = true := by
  decide +kernel

theorem t16_39 : stripOne I mdl 16 39 12 12 = true := by
  decide +kernel

theorem t16_40 : stripOne I mdl 16 40 12 12 = true := by
  decide +kernel

theorem t16_41 : stripOne I mdl 16 41 12 12 = true := by
  decide +kernel

theorem t16_42 : stripOne I mdl 16 42 12 12 = true := by
  decide +kernel

theorem t16_43 : stripOne I mdl 16 43 12 12 = true := by
  decide +kernel

theorem t16_44 : stripOne I mdl 16 44 12 12 = true := by
  decide +kernel

theorem t16_45 : stripOne I mdl 16 45 12 12 = true := by
  decide +kernel

theorem t16_46 : stripOne I mdl 16 46 12 12 = true := by
  decide +kernel

theorem t16_47 : stripOne I mdl 16 47 12 12 = true := by
  decide +kernel

theorem t16_48 : stripOne I mdl 16 48 12 12 = true := by
  decide +kernel

theorem t16_49 : stripOne I mdl 16 49 12 12 = true := by
  decide +kernel

theorem t16_50 : stripOne I mdl 16 50 12 12 = true := by
  decide +kernel

theorem t16_51 : stripOne I mdl 16 51 12 12 = true := by
  decide +kernel

theorem t16_52 : stripOne I mdl 16 52 12 12 = true := by
  decide +kernel

theorem t16_53 : stripOne I mdl 16 53 12 12 = true := by
  decide +kernel

theorem t16_54 : stripOne I mdl 16 54 12 12 = true := by
  decide +kernel

theorem s16 : StripPasses I mdl 16 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t16_00⟩, ⟨_, _, t16_01⟩, ⟨_, _, t16_02⟩, ⟨_, _, t16_03⟩, ⟨_, _, t16_04⟩, ⟨_, _, t16_05⟩, ⟨_, _, t16_06⟩, ⟨_, _, t16_07⟩, ⟨_, _, t16_08⟩, ⟨_, _, t16_09⟩, ⟨_, _, t16_10⟩, ⟨_, _, t16_11⟩, ⟨_, _, t16_12⟩, ⟨_, _, t16_13⟩, ⟨_, _, t16_14⟩, ⟨_, _, t16_15⟩, ⟨_, _, t16_16⟩, ⟨_, _, t16_17⟩, ⟨_, _, t16_18⟩, ⟨_, _, t16_19⟩, ⟨_, _, t16_20⟩, ⟨_, _, t16_21⟩, ⟨_, _, t16_22⟩, ⟨_, _, t16_23⟩, ⟨_, _, t16_24⟩, ⟨_, _, t16_25⟩, ⟨_, _, t16_26⟩, ⟨_, _, t16_27⟩, ⟨_, _, t16_28⟩, ⟨_, _, t16_29⟩, ⟨_, _, t16_30⟩, ⟨_, _, t16_31⟩, ⟨_, _, t16_32⟩, ⟨_, _, t16_33⟩, ⟨_, _, t16_34⟩, ⟨_, _, t16_35⟩, ⟨_, _, t16_36⟩, ⟨_, _, t16_37⟩, ⟨_, _, t16_38⟩, ⟨_, _, t16_39⟩, ⟨_, _, t16_40⟩, ⟨_, _, t16_41⟩, ⟨_, _, t16_42⟩, ⟨_, _, t16_43⟩, ⟨_, _, t16_44⟩, ⟨_, _, t16_45⟩, ⟨_, _, t16_46⟩, ⟨_, _, t16_47⟩, ⟨_, _, t16_48⟩, ⟨_, _, t16_49⟩, ⟨_, _, t16_50⟩, ⟨_, _, t16_51⟩, ⟨_, _, t16_52⟩, ⟨_, _, t16_53⟩, ⟨_, _, t16_54⟩])

end Erdos883.MidCerts.I25000
