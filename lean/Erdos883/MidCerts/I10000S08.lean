import Erdos883.MidCerts.I10000

/-! Strip box `(8, 8, 19)` on `[10000, 16000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid

theorem t08_00 : stripOne I mdl 8 0 12 12 = true := by
  decide +kernel

theorem t08_01 : stripOne I mdl 8 1 12 12 = true := by
  decide +kernel

theorem t08_02 : stripOne I mdl 8 2 12 12 = true := by
  decide +kernel

theorem t08_03 : stripOne I mdl 8 3 12 12 = true := by
  decide +kernel

theorem t08_04 : stripOne I mdl 8 4 12 12 = true := by
  decide +kernel

theorem t08_05 : stripOne I mdl 8 5 12 12 = true := by
  decide +kernel

theorem t08_06 : stripOne I mdl 8 6 12 12 = true := by
  decide +kernel

theorem t08_07 : stripOne I mdl 8 7 12 12 = true := by
  decide +kernel

theorem t08_08 : stripOne I mdl 8 8 12 12 = true := by
  decide +kernel

theorem t08_09 : stripOne I mdl 8 9 12 12 = true := by
  decide +kernel

theorem t08_10 : stripOne I mdl 8 10 12 12 = true := by
  decide +kernel

theorem t08_11 : stripOne I mdl 8 11 12 12 = true := by
  decide +kernel

theorem t08_12 : stripOne I mdl 8 12 12 12 = true := by
  decide +kernel

theorem t08_13 : stripOne I mdl 8 13 12 12 = true := by
  decide +kernel

theorem t08_14 : stripOne I mdl 8 14 12 12 = true := by
  decide +kernel

theorem t08_15 : stripOne I mdl 8 15 12 12 = true := by
  decide +kernel

theorem t08_16 : stripOne I mdl 8 16 12 12 = true := by
  decide +kernel

theorem t08_17 : stripOne I mdl 8 17 12 12 = true := by
  decide +kernel

theorem t08_18 : stripOne I mdl 8 18 12 12 = true := by
  decide +kernel

theorem t08_19 : stripOne I mdl 8 19 12 12 = true := by
  decide +kernel

theorem t08_20 : stripOne I mdl 8 20 12 12 = true := by
  decide +kernel

theorem t08_21 : stripOne I mdl 8 21 12 12 = true := by
  decide +kernel

theorem t08_22 : stripOne I mdl 8 22 12 12 = true := by
  decide +kernel

theorem t08_23 : stripOne I mdl 8 23 12 12 = true := by
  decide +kernel

theorem t08_24 : stripOne I mdl 8 24 12 12 = true := by
  decide +kernel

theorem t08_25 : stripOne I mdl 8 25 12 12 = true := by
  decide +kernel

theorem t08_26 : stripOne I mdl 8 26 12 12 = true := by
  decide +kernel

theorem t08_27 : stripOne I mdl 8 27 12 12 = true := by
  decide +kernel

theorem t08_28 : stripOne I mdl 8 28 12 12 = true := by
  decide +kernel

theorem t08_29 : stripOne I mdl 8 29 12 12 = true := by
  decide +kernel

theorem t08_30 : stripOne I mdl 8 30 12 12 = true := by
  decide +kernel

theorem t08_31 : stripOne I mdl 8 31 12 12 = true := by
  decide +kernel

theorem t08_32 : stripOne I mdl 8 32 12 12 = true := by
  decide +kernel

theorem t08_33 : stripOne I mdl 8 33 12 12 = true := by
  decide +kernel

theorem t08_34 : stripOne I mdl 8 34 12 12 = true := by
  decide +kernel

theorem t08_35 : stripOne I mdl 8 35 12 12 = true := by
  decide +kernel

theorem t08_36 : stripOne I mdl 8 36 12 12 = true := by
  decide +kernel

theorem t08_37 : stripOne I mdl 8 37 12 12 = true := by
  decide +kernel

theorem t08_38 : stripOne I mdl 8 38 12 12 = true := by
  decide +kernel

theorem t08_39 : stripOne I mdl 8 39 12 12 = true := by
  decide +kernel

theorem t08_40 : stripOne I mdl 8 40 12 12 = true := by
  decide +kernel

theorem t08_41 : stripOne I mdl 8 41 12 12 = true := by
  decide +kernel

theorem t08_42 : stripOne I mdl 8 42 12 12 = true := by
  decide +kernel

theorem t08_43 : stripOne I mdl 8 43 12 12 = true := by
  decide +kernel

theorem t08_44 : stripOne I mdl 8 44 12 12 = true := by
  decide +kernel

theorem t08_45 : stripOne I mdl 8 45 12 12 = true := by
  decide +kernel

theorem t08_46 : stripOne I mdl 8 46 12 12 = true := by
  decide +kernel

theorem t08_47 : stripOne I mdl 8 47 12 12 = true := by
  decide +kernel

theorem t08_48 : stripOne I mdl 8 48 12 12 = true := by
  decide +kernel

theorem t08_49 : stripOne I mdl 8 49 12 12 = true := by
  decide +kernel

theorem t08_50 : stripOne I mdl 8 50 12 12 = true := by
  decide +kernel

theorem t08_51 : stripOne I mdl 8 51 12 12 = true := by
  decide +kernel

theorem t08_52 : stripOne I mdl 8 52 12 12 = true := by
  decide +kernel

theorem t08_53 : stripOne I mdl 8 53 12 12 = true := by
  decide +kernel

theorem t08_54 : stripOne I mdl 8 54 12 12 = true := by
  decide +kernel

theorem s08 : StripPasses I mdl 8 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t08_00⟩, ⟨_, _, t08_01⟩, ⟨_, _, t08_02⟩, ⟨_, _, t08_03⟩, ⟨_, _, t08_04⟩, ⟨_, _, t08_05⟩, ⟨_, _, t08_06⟩, ⟨_, _, t08_07⟩, ⟨_, _, t08_08⟩, ⟨_, _, t08_09⟩, ⟨_, _, t08_10⟩, ⟨_, _, t08_11⟩, ⟨_, _, t08_12⟩, ⟨_, _, t08_13⟩, ⟨_, _, t08_14⟩, ⟨_, _, t08_15⟩, ⟨_, _, t08_16⟩, ⟨_, _, t08_17⟩, ⟨_, _, t08_18⟩, ⟨_, _, t08_19⟩, ⟨_, _, t08_20⟩, ⟨_, _, t08_21⟩, ⟨_, _, t08_22⟩, ⟨_, _, t08_23⟩, ⟨_, _, t08_24⟩, ⟨_, _, t08_25⟩, ⟨_, _, t08_26⟩, ⟨_, _, t08_27⟩, ⟨_, _, t08_28⟩, ⟨_, _, t08_29⟩, ⟨_, _, t08_30⟩, ⟨_, _, t08_31⟩, ⟨_, _, t08_32⟩, ⟨_, _, t08_33⟩, ⟨_, _, t08_34⟩, ⟨_, _, t08_35⟩, ⟨_, _, t08_36⟩, ⟨_, _, t08_37⟩, ⟨_, _, t08_38⟩, ⟨_, _, t08_39⟩, ⟨_, _, t08_40⟩, ⟨_, _, t08_41⟩, ⟨_, _, t08_42⟩, ⟨_, _, t08_43⟩, ⟨_, _, t08_44⟩, ⟨_, _, t08_45⟩, ⟨_, _, t08_46⟩, ⟨_, _, t08_47⟩, ⟨_, _, t08_48⟩, ⟨_, _, t08_49⟩, ⟨_, _, t08_50⟩, ⟨_, _, t08_51⟩, ⟨_, _, t08_52⟩, ⟨_, _, t08_53⟩, ⟨_, _, t08_54⟩])

end Erdos883.MidCerts.I10000
