import Erdos883.MidCerts.I16000

/-! Strip box `(7, 7, 19)` on `[16000, 25000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I16000

open Erdos883.Mid

theorem t07_00 : stripOne I mdl 7 0 12 12 = true := by
  decide +kernel

theorem t07_01 : stripOne I mdl 7 1 12 12 = true := by
  decide +kernel

theorem t07_02 : stripOne I mdl 7 2 12 12 = true := by
  decide +kernel

theorem t07_03 : stripOne I mdl 7 3 12 12 = true := by
  decide +kernel

theorem t07_04 : stripOne I mdl 7 4 12 12 = true := by
  decide +kernel

theorem t07_05 : stripOne I mdl 7 5 12 12 = true := by
  decide +kernel

theorem t07_06 : stripOne I mdl 7 6 12 12 = true := by
  decide +kernel

theorem t07_07 : stripOne I mdl 7 7 12 12 = true := by
  decide +kernel

theorem t07_08 : stripOne I mdl 7 8 12 12 = true := by
  decide +kernel

theorem t07_09 : stripOne I mdl 7 9 12 12 = true := by
  decide +kernel

theorem t07_10 : stripOne I mdl 7 10 12 12 = true := by
  decide +kernel

theorem t07_11 : stripOne I mdl 7 11 12 12 = true := by
  decide +kernel

theorem t07_12 : stripOne I mdl 7 12 12 12 = true := by
  decide +kernel

theorem t07_13 : stripOne I mdl 7 13 12 12 = true := by
  decide +kernel

theorem t07_14 : stripOne I mdl 7 14 12 12 = true := by
  decide +kernel

theorem t07_15 : stripOne I mdl 7 15 12 12 = true := by
  decide +kernel

theorem t07_16 : stripOne I mdl 7 16 12 12 = true := by
  decide +kernel

theorem t07_17 : stripOne I mdl 7 17 12 12 = true := by
  decide +kernel

theorem t07_18 : stripOne I mdl 7 18 12 12 = true := by
  decide +kernel

theorem t07_19 : stripOne I mdl 7 19 12 12 = true := by
  decide +kernel

theorem t07_20 : stripOne I mdl 7 20 12 12 = true := by
  decide +kernel

theorem t07_21 : stripOne I mdl 7 21 12 12 = true := by
  decide +kernel

theorem t07_22 : stripOne I mdl 7 22 12 12 = true := by
  decide +kernel

theorem t07_23 : stripOne I mdl 7 23 12 12 = true := by
  decide +kernel

theorem t07_24 : stripOne I mdl 7 24 12 12 = true := by
  decide +kernel

theorem t07_25 : stripOne I mdl 7 25 12 12 = true := by
  decide +kernel

theorem t07_26 : stripOne I mdl 7 26 12 12 = true := by
  decide +kernel

theorem t07_27 : stripOne I mdl 7 27 12 12 = true := by
  decide +kernel

theorem t07_28 : stripOne I mdl 7 28 12 12 = true := by
  decide +kernel

theorem t07_29 : stripOne I mdl 7 29 12 12 = true := by
  decide +kernel

theorem t07_30 : stripOne I mdl 7 30 12 12 = true := by
  decide +kernel

theorem t07_31 : stripOne I mdl 7 31 12 12 = true := by
  decide +kernel

theorem t07_32 : stripOne I mdl 7 32 12 12 = true := by
  decide +kernel

theorem t07_33 : stripOne I mdl 7 33 12 12 = true := by
  decide +kernel

theorem t07_34 : stripOne I mdl 7 34 12 12 = true := by
  decide +kernel

theorem t07_35 : stripOne I mdl 7 35 12 12 = true := by
  decide +kernel

theorem t07_36 : stripOne I mdl 7 36 12 12 = true := by
  decide +kernel

theorem t07_37 : stripOne I mdl 7 37 12 12 = true := by
  decide +kernel

theorem t07_38 : stripOne I mdl 7 38 12 12 = true := by
  decide +kernel

theorem t07_39 : stripOne I mdl 7 39 12 12 = true := by
  decide +kernel

theorem t07_40 : stripOne I mdl 7 40 12 12 = true := by
  decide +kernel

theorem t07_41 : stripOne I mdl 7 41 12 12 = true := by
  decide +kernel

theorem t07_42 : stripOne I mdl 7 42 12 12 = true := by
  decide +kernel

theorem t07_43 : stripOne I mdl 7 43 12 12 = true := by
  decide +kernel

theorem t07_44 : stripOne I mdl 7 44 12 12 = true := by
  decide +kernel

theorem t07_45 : stripOne I mdl 7 45 12 12 = true := by
  decide +kernel

theorem t07_46 : stripOne I mdl 7 46 12 12 = true := by
  decide +kernel

theorem t07_47 : stripOne I mdl 7 47 12 12 = true := by
  decide +kernel

theorem t07_48 : stripOne I mdl 7 48 12 12 = true := by
  decide +kernel

theorem t07_49 : stripOne I mdl 7 49 12 12 = true := by
  decide +kernel

theorem t07_50 : stripOne I mdl 7 50 12 12 = true := by
  decide +kernel

theorem t07_51 : stripOne I mdl 7 51 12 12 = true := by
  decide +kernel

theorem t07_52 : stripOne I mdl 7 52 12 12 = true := by
  decide +kernel

theorem t07_53 : stripOne I mdl 7 53 12 12 = true := by
  decide +kernel

theorem t07_54 : stripOne I mdl 7 54 12 12 = true := by
  decide +kernel

theorem s07 : StripPasses I mdl 7 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t07_00⟩, ⟨_, _, t07_01⟩, ⟨_, _, t07_02⟩, ⟨_, _, t07_03⟩, ⟨_, _, t07_04⟩, ⟨_, _, t07_05⟩, ⟨_, _, t07_06⟩, ⟨_, _, t07_07⟩, ⟨_, _, t07_08⟩, ⟨_, _, t07_09⟩, ⟨_, _, t07_10⟩, ⟨_, _, t07_11⟩, ⟨_, _, t07_12⟩, ⟨_, _, t07_13⟩, ⟨_, _, t07_14⟩, ⟨_, _, t07_15⟩, ⟨_, _, t07_16⟩, ⟨_, _, t07_17⟩, ⟨_, _, t07_18⟩, ⟨_, _, t07_19⟩, ⟨_, _, t07_20⟩, ⟨_, _, t07_21⟩, ⟨_, _, t07_22⟩, ⟨_, _, t07_23⟩, ⟨_, _, t07_24⟩, ⟨_, _, t07_25⟩, ⟨_, _, t07_26⟩, ⟨_, _, t07_27⟩, ⟨_, _, t07_28⟩, ⟨_, _, t07_29⟩, ⟨_, _, t07_30⟩, ⟨_, _, t07_31⟩, ⟨_, _, t07_32⟩, ⟨_, _, t07_33⟩, ⟨_, _, t07_34⟩, ⟨_, _, t07_35⟩, ⟨_, _, t07_36⟩, ⟨_, _, t07_37⟩, ⟨_, _, t07_38⟩, ⟨_, _, t07_39⟩, ⟨_, _, t07_40⟩, ⟨_, _, t07_41⟩, ⟨_, _, t07_42⟩, ⟨_, _, t07_43⟩, ⟨_, _, t07_44⟩, ⟨_, _, t07_45⟩, ⟨_, _, t07_46⟩, ⟨_, _, t07_47⟩, ⟨_, _, t07_48⟩, ⟨_, _, t07_49⟩, ⟨_, _, t07_50⟩, ⟨_, _, t07_51⟩, ⟨_, _, t07_52⟩, ⟨_, _, t07_53⟩, ⟨_, _, t07_54⟩])

end Erdos883.MidCerts.I16000
