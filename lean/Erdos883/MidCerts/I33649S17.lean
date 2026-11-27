import Erdos883.MidCerts.I33649

/-! Strip box `(17, 17, 19)` on `[33649, 50000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid

theorem t17_00 : stripOne I mdl 17 0 12 12 = true := by
  decide +kernel

theorem t17_01 : stripOne I mdl 17 1 12 12 = true := by
  decide +kernel

theorem t17_02 : stripOne I mdl 17 2 12 12 = true := by
  decide +kernel

theorem t17_03 : stripOne I mdl 17 3 12 12 = true := by
  decide +kernel

theorem t17_04 : stripOne I mdl 17 4 12 12 = true := by
  decide +kernel

theorem t17_05 : stripOne I mdl 17 5 12 12 = true := by
  decide +kernel

theorem t17_06 : stripOne I mdl 17 6 12 12 = true := by
  decide +kernel

theorem t17_07 : stripOne I mdl 17 7 12 12 = true := by
  decide +kernel

theorem t17_08 : stripOne I mdl 17 8 12 12 = true := by
  decide +kernel

theorem t17_09 : stripOne I mdl 17 9 12 12 = true := by
  decide +kernel

theorem t17_10 : stripOne I mdl 17 10 12 12 = true := by
  decide +kernel

theorem t17_11 : stripOne I mdl 17 11 12 12 = true := by
  decide +kernel

theorem t17_12 : stripOne I mdl 17 12 12 12 = true := by
  decide +kernel

theorem t17_13 : stripOne I mdl 17 13 12 12 = true := by
  decide +kernel

theorem t17_14 : stripOne I mdl 17 14 12 12 = true := by
  decide +kernel

theorem t17_15 : stripOne I mdl 17 15 12 12 = true := by
  decide +kernel

theorem t17_16 : stripOne I mdl 17 16 12 12 = true := by
  decide +kernel

theorem t17_17 : stripOne I mdl 17 17 12 12 = true := by
  decide +kernel

theorem t17_18 : stripOne I mdl 17 18 12 12 = true := by
  decide +kernel

theorem t17_19 : stripOne I mdl 17 19 12 12 = true := by
  decide +kernel

theorem t17_20 : stripOne I mdl 17 20 12 12 = true := by
  decide +kernel

theorem t17_21 : stripOne I mdl 17 21 12 12 = true := by
  decide +kernel

theorem t17_22 : stripOne I mdl 17 22 12 12 = true := by
  decide +kernel

theorem t17_23 : stripOne I mdl 17 23 12 12 = true := by
  decide +kernel

theorem t17_24 : stripOne I mdl 17 24 12 12 = true := by
  decide +kernel

theorem t17_25 : stripOne I mdl 17 25 12 12 = true := by
  decide +kernel

theorem t17_26 : stripOne I mdl 17 26 12 12 = true := by
  decide +kernel

theorem t17_27 : stripOne I mdl 17 27 12 12 = true := by
  decide +kernel

theorem t17_28 : stripOne I mdl 17 28 12 12 = true := by
  decide +kernel

theorem t17_29 : stripOne I mdl 17 29 12 12 = true := by
  decide +kernel

theorem t17_30 : stripOne I mdl 17 30 12 12 = true := by
  decide +kernel

theorem t17_31 : stripOne I mdl 17 31 12 12 = true := by
  decide +kernel

theorem t17_32 : stripOne I mdl 17 32 12 12 = true := by
  decide +kernel

theorem t17_33 : stripOne I mdl 17 33 12 12 = true := by
  decide +kernel

theorem t17_34 : stripOne I mdl 17 34 12 12 = true := by
  decide +kernel

theorem t17_35 : stripOne I mdl 17 35 12 12 = true := by
  decide +kernel

theorem t17_36 : stripOne I mdl 17 36 12 12 = true := by
  decide +kernel

theorem t17_37 : stripOne I mdl 17 37 12 12 = true := by
  decide +kernel

theorem t17_38 : stripOne I mdl 17 38 12 12 = true := by
  decide +kernel

theorem t17_39 : stripOne I mdl 17 39 12 12 = true := by
  decide +kernel

theorem t17_40 : stripOne I mdl 17 40 12 12 = true := by
  decide +kernel

theorem t17_41 : stripOne I mdl 17 41 12 12 = true := by
  decide +kernel

theorem t17_42 : stripOne I mdl 17 42 12 12 = true := by
  decide +kernel

theorem t17_43 : stripOne I mdl 17 43 12 12 = true := by
  decide +kernel

theorem t17_44 : stripOne I mdl 17 44 12 12 = true := by
  decide +kernel

theorem t17_45 : stripOne I mdl 17 45 12 12 = true := by
  decide +kernel

theorem t17_46 : stripOne I mdl 17 46 12 12 = true := by
  decide +kernel

theorem t17_47 : stripOne I mdl 17 47 12 12 = true := by
  decide +kernel

theorem t17_48 : stripOne I mdl 17 48 12 12 = true := by
  decide +kernel

theorem t17_49 : stripOne I mdl 17 49 12 12 = true := by
  decide +kernel

theorem t17_50 : stripOne I mdl 17 50 12 12 = true := by
  decide +kernel

theorem t17_51 : stripOne I mdl 17 51 12 12 = true := by
  decide +kernel

theorem t17_52 : stripOne I mdl 17 52 12 12 = true := by
  decide +kernel

theorem t17_53 : stripOne I mdl 17 53 12 12 = true := by
  decide +kernel

theorem t17_54 : stripOne I mdl 17 54 12 12 = true := by
  decide +kernel

theorem s17 : StripPasses I mdl 17 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t17_00⟩, ⟨_, _, t17_01⟩, ⟨_, _, t17_02⟩, ⟨_, _, t17_03⟩, ⟨_, _, t17_04⟩, ⟨_, _, t17_05⟩, ⟨_, _, t17_06⟩, ⟨_, _, t17_07⟩, ⟨_, _, t17_08⟩, ⟨_, _, t17_09⟩, ⟨_, _, t17_10⟩, ⟨_, _, t17_11⟩, ⟨_, _, t17_12⟩, ⟨_, _, t17_13⟩, ⟨_, _, t17_14⟩, ⟨_, _, t17_15⟩, ⟨_, _, t17_16⟩, ⟨_, _, t17_17⟩, ⟨_, _, t17_18⟩, ⟨_, _, t17_19⟩, ⟨_, _, t17_20⟩, ⟨_, _, t17_21⟩, ⟨_, _, t17_22⟩, ⟨_, _, t17_23⟩, ⟨_, _, t17_24⟩, ⟨_, _, t17_25⟩, ⟨_, _, t17_26⟩, ⟨_, _, t17_27⟩, ⟨_, _, t17_28⟩, ⟨_, _, t17_29⟩, ⟨_, _, t17_30⟩, ⟨_, _, t17_31⟩, ⟨_, _, t17_32⟩, ⟨_, _, t17_33⟩, ⟨_, _, t17_34⟩, ⟨_, _, t17_35⟩, ⟨_, _, t17_36⟩, ⟨_, _, t17_37⟩, ⟨_, _, t17_38⟩, ⟨_, _, t17_39⟩, ⟨_, _, t17_40⟩, ⟨_, _, t17_41⟩, ⟨_, _, t17_42⟩, ⟨_, _, t17_43⟩, ⟨_, _, t17_44⟩, ⟨_, _, t17_45⟩, ⟨_, _, t17_46⟩, ⟨_, _, t17_47⟩, ⟨_, _, t17_48⟩, ⟨_, _, t17_49⟩, ⟨_, _, t17_50⟩, ⟨_, _, t17_51⟩, ⟨_, _, t17_52⟩, ⟨_, _, t17_53⟩, ⟨_, _, t17_54⟩])

end Erdos883.MidCerts.I33649
