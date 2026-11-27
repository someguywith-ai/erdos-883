import Erdos883.MidCerts.I50000

/-! Strip box `(10, 10, 19)` on `[50000, 81578]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I50000

open Erdos883.Mid

theorem t10_00 : stripOne I mdl 10 0 12 12 = true := by
  decide +kernel

theorem t10_01 : stripOne I mdl 10 1 12 12 = true := by
  decide +kernel

theorem t10_02 : stripOne I mdl 10 2 12 12 = true := by
  decide +kernel

theorem t10_03 : stripOne I mdl 10 3 12 12 = true := by
  decide +kernel

theorem t10_04 : stripOne I mdl 10 4 12 12 = true := by
  decide +kernel

theorem t10_05 : stripOne I mdl 10 5 12 12 = true := by
  decide +kernel

theorem t10_06 : stripOne I mdl 10 6 12 12 = true := by
  decide +kernel

theorem t10_07 : stripOne I mdl 10 7 12 12 = true := by
  decide +kernel

theorem t10_08 : stripOne I mdl 10 8 12 12 = true := by
  decide +kernel

theorem t10_09 : stripOne I mdl 10 9 12 12 = true := by
  decide +kernel

theorem t10_10 : stripOne I mdl 10 10 12 12 = true := by
  decide +kernel

theorem t10_11 : stripOne I mdl 10 11 12 12 = true := by
  decide +kernel

theorem t10_12 : stripOne I mdl 10 12 12 12 = true := by
  decide +kernel

theorem t10_13 : stripOne I mdl 10 13 12 12 = true := by
  decide +kernel

theorem t10_14 : stripOne I mdl 10 14 12 12 = true := by
  decide +kernel

theorem t10_15 : stripOne I mdl 10 15 12 12 = true := by
  decide +kernel

theorem t10_16 : stripOne I mdl 10 16 12 12 = true := by
  decide +kernel

theorem t10_17 : stripOne I mdl 10 17 12 12 = true := by
  decide +kernel

theorem t10_18 : stripOne I mdl 10 18 12 12 = true := by
  decide +kernel

theorem t10_19 : stripOne I mdl 10 19 12 12 = true := by
  decide +kernel

theorem t10_20 : stripOne I mdl 10 20 12 12 = true := by
  decide +kernel

theorem t10_21 : stripOne I mdl 10 21 12 12 = true := by
  decide +kernel

theorem t10_22 : stripOne I mdl 10 22 12 12 = true := by
  decide +kernel

theorem t10_23 : stripOne I mdl 10 23 12 12 = true := by
  decide +kernel

theorem t10_24 : stripOne I mdl 10 24 12 12 = true := by
  decide +kernel

theorem t10_25 : stripOne I mdl 10 25 12 12 = true := by
  decide +kernel

theorem t10_26 : stripOne I mdl 10 26 12 12 = true := by
  decide +kernel

theorem t10_27 : stripOne I mdl 10 27 12 12 = true := by
  decide +kernel

theorem t10_28 : stripOne I mdl 10 28 12 12 = true := by
  decide +kernel

theorem t10_29 : stripOne I mdl 10 29 12 12 = true := by
  decide +kernel

theorem t10_30 : stripOne I mdl 10 30 12 12 = true := by
  decide +kernel

theorem t10_31 : stripOne I mdl 10 31 12 12 = true := by
  decide +kernel

theorem t10_32 : stripOne I mdl 10 32 12 12 = true := by
  decide +kernel

theorem t10_33 : stripOne I mdl 10 33 12 12 = true := by
  decide +kernel

theorem t10_34 : stripOne I mdl 10 34 12 12 = true := by
  decide +kernel

theorem t10_35 : stripOne I mdl 10 35 12 12 = true := by
  decide +kernel

theorem t10_36 : stripOne I mdl 10 36 12 12 = true := by
  decide +kernel

theorem t10_37 : stripOne I mdl 10 37 12 12 = true := by
  decide +kernel

theorem t10_38 : stripOne I mdl 10 38 12 12 = true := by
  decide +kernel

theorem t10_39 : stripOne I mdl 10 39 12 12 = true := by
  decide +kernel

theorem t10_40 : stripOne I mdl 10 40 12 12 = true := by
  decide +kernel

theorem t10_41 : stripOne I mdl 10 41 12 12 = true := by
  decide +kernel

theorem t10_42 : stripOne I mdl 10 42 12 12 = true := by
  decide +kernel

theorem t10_43 : stripOne I mdl 10 43 12 12 = true := by
  decide +kernel

theorem t10_44 : stripOne I mdl 10 44 12 12 = true := by
  decide +kernel

theorem t10_45 : stripOne I mdl 10 45 12 12 = true := by
  decide +kernel

theorem t10_46 : stripOne I mdl 10 46 12 12 = true := by
  decide +kernel

theorem t10_47 : stripOne I mdl 10 47 12 12 = true := by
  decide +kernel

theorem t10_48 : stripOne I mdl 10 48 12 12 = true := by
  decide +kernel

theorem t10_49 : stripOne I mdl 10 49 12 12 = true := by
  decide +kernel

theorem t10_50 : stripOne I mdl 10 50 12 12 = true := by
  decide +kernel

theorem t10_51 : stripOne I mdl 10 51 12 12 = true := by
  decide +kernel

theorem t10_52 : stripOne I mdl 10 52 12 12 = true := by
  decide +kernel

theorem t10_53 : stripOne I mdl 10 53 12 12 = true := by
  decide +kernel

theorem t10_54 : stripOne I mdl 10 54 12 12 = true := by
  decide +kernel

theorem s10 : StripPasses I mdl 10 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t10_00⟩, ⟨_, _, t10_01⟩, ⟨_, _, t10_02⟩, ⟨_, _, t10_03⟩, ⟨_, _, t10_04⟩, ⟨_, _, t10_05⟩, ⟨_, _, t10_06⟩, ⟨_, _, t10_07⟩, ⟨_, _, t10_08⟩, ⟨_, _, t10_09⟩, ⟨_, _, t10_10⟩, ⟨_, _, t10_11⟩, ⟨_, _, t10_12⟩, ⟨_, _, t10_13⟩, ⟨_, _, t10_14⟩, ⟨_, _, t10_15⟩, ⟨_, _, t10_16⟩, ⟨_, _, t10_17⟩, ⟨_, _, t10_18⟩, ⟨_, _, t10_19⟩, ⟨_, _, t10_20⟩, ⟨_, _, t10_21⟩, ⟨_, _, t10_22⟩, ⟨_, _, t10_23⟩, ⟨_, _, t10_24⟩, ⟨_, _, t10_25⟩, ⟨_, _, t10_26⟩, ⟨_, _, t10_27⟩, ⟨_, _, t10_28⟩, ⟨_, _, t10_29⟩, ⟨_, _, t10_30⟩, ⟨_, _, t10_31⟩, ⟨_, _, t10_32⟩, ⟨_, _, t10_33⟩, ⟨_, _, t10_34⟩, ⟨_, _, t10_35⟩, ⟨_, _, t10_36⟩, ⟨_, _, t10_37⟩, ⟨_, _, t10_38⟩, ⟨_, _, t10_39⟩, ⟨_, _, t10_40⟩, ⟨_, _, t10_41⟩, ⟨_, _, t10_42⟩, ⟨_, _, t10_43⟩, ⟨_, _, t10_44⟩, ⟨_, _, t10_45⟩, ⟨_, _, t10_46⟩, ⟨_, _, t10_47⟩, ⟨_, _, t10_48⟩, ⟨_, _, t10_49⟩, ⟨_, _, t10_50⟩, ⟨_, _, t10_51⟩, ⟨_, _, t10_52⟩, ⟨_, _, t10_53⟩, ⟨_, _, t10_54⟩])

end Erdos883.MidCerts.I50000
