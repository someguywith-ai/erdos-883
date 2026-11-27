import Erdos883.MidCerts.I10000

/-! Strip box `(14, 14, 19)` on `[10000, 16000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid

theorem t14_00 : stripOne I mdl 14 0 12 12 = true := by
  decide +kernel

theorem t14_01 : stripOne I mdl 14 1 12 12 = true := by
  decide +kernel

theorem t14_02 : stripOne I mdl 14 2 12 12 = true := by
  decide +kernel

theorem t14_03 : stripOne I mdl 14 3 12 12 = true := by
  decide +kernel

theorem t14_04 : stripOne I mdl 14 4 12 12 = true := by
  decide +kernel

theorem t14_05 : stripOne I mdl 14 5 12 12 = true := by
  decide +kernel

theorem t14_06 : stripOne I mdl 14 6 12 12 = true := by
  decide +kernel

theorem t14_07 : stripOne I mdl 14 7 12 12 = true := by
  decide +kernel

theorem t14_08 : stripOne I mdl 14 8 12 12 = true := by
  decide +kernel

theorem t14_09 : stripOne I mdl 14 9 12 12 = true := by
  decide +kernel

theorem t14_10 : stripOne I mdl 14 10 12 12 = true := by
  decide +kernel

theorem t14_11 : stripOne I mdl 14 11 12 12 = true := by
  decide +kernel

theorem t14_12 : stripOne I mdl 14 12 12 12 = true := by
  decide +kernel

theorem t14_13 : stripOne I mdl 14 13 12 12 = true := by
  decide +kernel

theorem t14_14 : stripOne I mdl 14 14 12 12 = true := by
  decide +kernel

theorem t14_15 : stripOne I mdl 14 15 12 12 = true := by
  decide +kernel

theorem t14_16 : stripOne I mdl 14 16 12 12 = true := by
  decide +kernel

theorem t14_17 : stripOne I mdl 14 17 12 12 = true := by
  decide +kernel

theorem t14_18 : stripOne I mdl 14 18 12 12 = true := by
  decide +kernel

theorem t14_19 : stripOne I mdl 14 19 12 12 = true := by
  decide +kernel

theorem t14_20 : stripOne I mdl 14 20 12 12 = true := by
  decide +kernel

theorem t14_21 : stripOne I mdl 14 21 12 12 = true := by
  decide +kernel

theorem t14_22 : stripOne I mdl 14 22 12 12 = true := by
  decide +kernel

theorem t14_23 : stripOne I mdl 14 23 12 12 = true := by
  decide +kernel

theorem t14_24 : stripOne I mdl 14 24 12 12 = true := by
  decide +kernel

theorem t14_25 : stripOne I mdl 14 25 12 12 = true := by
  decide +kernel

theorem t14_26 : stripOne I mdl 14 26 12 12 = true := by
  decide +kernel

theorem t14_27 : stripOne I mdl 14 27 12 12 = true := by
  decide +kernel

theorem t14_28 : stripOne I mdl 14 28 12 12 = true := by
  decide +kernel

theorem t14_29 : stripOne I mdl 14 29 12 12 = true := by
  decide +kernel

theorem t14_30 : stripOne I mdl 14 30 12 12 = true := by
  decide +kernel

theorem t14_31 : stripOne I mdl 14 31 12 12 = true := by
  decide +kernel

theorem t14_32 : stripOne I mdl 14 32 12 12 = true := by
  decide +kernel

theorem t14_33 : stripOne I mdl 14 33 12 12 = true := by
  decide +kernel

theorem t14_34 : stripOne I mdl 14 34 12 12 = true := by
  decide +kernel

theorem t14_35 : stripOne I mdl 14 35 12 12 = true := by
  decide +kernel

theorem t14_36 : stripOne I mdl 14 36 12 12 = true := by
  decide +kernel

theorem t14_37 : stripOne I mdl 14 37 12 12 = true := by
  decide +kernel

theorem t14_38 : stripOne I mdl 14 38 12 12 = true := by
  decide +kernel

theorem t14_39 : stripOne I mdl 14 39 12 12 = true := by
  decide +kernel

theorem t14_40 : stripOne I mdl 14 40 12 12 = true := by
  decide +kernel

theorem t14_41 : stripOne I mdl 14 41 12 12 = true := by
  decide +kernel

theorem t14_42 : stripOne I mdl 14 42 12 12 = true := by
  decide +kernel

theorem t14_43 : stripOne I mdl 14 43 12 12 = true := by
  decide +kernel

theorem t14_44 : stripOne I mdl 14 44 12 12 = true := by
  decide +kernel

theorem t14_45 : stripOne I mdl 14 45 12 12 = true := by
  decide +kernel

theorem t14_46 : stripOne I mdl 14 46 12 12 = true := by
  decide +kernel

theorem t14_47 : stripOne I mdl 14 47 12 12 = true := by
  decide +kernel

theorem t14_48 : stripOne I mdl 14 48 12 12 = true := by
  decide +kernel

theorem t14_49 : stripOne I mdl 14 49 12 12 = true := by
  decide +kernel

theorem t14_50 : stripOne I mdl 14 50 12 12 = true := by
  decide +kernel

theorem t14_51 : stripOne I mdl 14 51 12 12 = true := by
  decide +kernel

theorem t14_52 : stripOne I mdl 14 52 12 12 = true := by
  decide +kernel

theorem t14_53 : stripOne I mdl 14 53 12 12 = true := by
  decide +kernel

theorem t14_54 : stripOne I mdl 14 54 12 12 = true := by
  decide +kernel

theorem s14 : StripPasses I mdl 14 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t14_00⟩, ⟨_, _, t14_01⟩, ⟨_, _, t14_02⟩, ⟨_, _, t14_03⟩, ⟨_, _, t14_04⟩, ⟨_, _, t14_05⟩, ⟨_, _, t14_06⟩, ⟨_, _, t14_07⟩, ⟨_, _, t14_08⟩, ⟨_, _, t14_09⟩, ⟨_, _, t14_10⟩, ⟨_, _, t14_11⟩, ⟨_, _, t14_12⟩, ⟨_, _, t14_13⟩, ⟨_, _, t14_14⟩, ⟨_, _, t14_15⟩, ⟨_, _, t14_16⟩, ⟨_, _, t14_17⟩, ⟨_, _, t14_18⟩, ⟨_, _, t14_19⟩, ⟨_, _, t14_20⟩, ⟨_, _, t14_21⟩, ⟨_, _, t14_22⟩, ⟨_, _, t14_23⟩, ⟨_, _, t14_24⟩, ⟨_, _, t14_25⟩, ⟨_, _, t14_26⟩, ⟨_, _, t14_27⟩, ⟨_, _, t14_28⟩, ⟨_, _, t14_29⟩, ⟨_, _, t14_30⟩, ⟨_, _, t14_31⟩, ⟨_, _, t14_32⟩, ⟨_, _, t14_33⟩, ⟨_, _, t14_34⟩, ⟨_, _, t14_35⟩, ⟨_, _, t14_36⟩, ⟨_, _, t14_37⟩, ⟨_, _, t14_38⟩, ⟨_, _, t14_39⟩, ⟨_, _, t14_40⟩, ⟨_, _, t14_41⟩, ⟨_, _, t14_42⟩, ⟨_, _, t14_43⟩, ⟨_, _, t14_44⟩, ⟨_, _, t14_45⟩, ⟨_, _, t14_46⟩, ⟨_, _, t14_47⟩, ⟨_, _, t14_48⟩, ⟨_, _, t14_49⟩, ⟨_, _, t14_50⟩, ⟨_, _, t14_51⟩, ⟨_, _, t14_52⟩, ⟨_, _, t14_53⟩, ⟨_, _, t14_54⟩])

end Erdos883.MidCerts.I10000
