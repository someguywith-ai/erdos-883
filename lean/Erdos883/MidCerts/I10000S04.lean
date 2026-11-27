import Erdos883.MidCerts.I10000

/-! Strip box `(4, 4, 19)` on `[10000, 16000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid

theorem t04_00 : stripOne I mdl 4 0 12 12 = true := by
  decide +kernel

theorem t04_01 : stripOne I mdl 4 1 12 12 = true := by
  decide +kernel

theorem t04_02 : stripOne I mdl 4 2 12 12 = true := by
  decide +kernel

theorem t04_03 : stripOne I mdl 4 3 12 12 = true := by
  decide +kernel

theorem t04_04 : stripOne I mdl 4 4 12 12 = true := by
  decide +kernel

theorem t04_05 : stripOne I mdl 4 5 12 12 = true := by
  decide +kernel

theorem t04_06 : stripOne I mdl 4 6 12 12 = true := by
  decide +kernel

theorem t04_07 : stripOne I mdl 4 7 12 12 = true := by
  decide +kernel

theorem t04_08 : stripOne I mdl 4 8 12 12 = true := by
  decide +kernel

theorem t04_09 : stripOne I mdl 4 9 12 12 = true := by
  decide +kernel

theorem t04_10 : stripOne I mdl 4 10 12 12 = true := by
  decide +kernel

theorem t04_11 : stripOne I mdl 4 11 12 12 = true := by
  decide +kernel

theorem t04_12 : stripOne I mdl 4 12 12 12 = true := by
  decide +kernel

theorem t04_13 : stripOne I mdl 4 13 12 12 = true := by
  decide +kernel

theorem t04_14 : stripOne I mdl 4 14 12 12 = true := by
  decide +kernel

theorem t04_15 : stripOne I mdl 4 15 12 12 = true := by
  decide +kernel

theorem t04_16 : stripOne I mdl 4 16 12 12 = true := by
  decide +kernel

theorem t04_17 : stripOne I mdl 4 17 12 12 = true := by
  decide +kernel

theorem t04_18 : stripOne I mdl 4 18 12 12 = true := by
  decide +kernel

theorem t04_19 : stripOne I mdl 4 19 12 12 = true := by
  decide +kernel

theorem t04_20 : stripOne I mdl 4 20 12 12 = true := by
  decide +kernel

theorem t04_21 : stripOne I mdl 4 21 12 12 = true := by
  decide +kernel

theorem t04_22 : stripOne I mdl 4 22 12 12 = true := by
  decide +kernel

theorem t04_23 : stripOne I mdl 4 23 12 12 = true := by
  decide +kernel

theorem t04_24 : stripOne I mdl 4 24 12 12 = true := by
  decide +kernel

theorem t04_25 : stripOne I mdl 4 25 12 12 = true := by
  decide +kernel

theorem t04_26 : stripOne I mdl 4 26 12 12 = true := by
  decide +kernel

theorem t04_27 : stripOne I mdl 4 27 12 12 = true := by
  decide +kernel

theorem t04_28 : stripOne I mdl 4 28 12 12 = true := by
  decide +kernel

theorem t04_29 : stripOne I mdl 4 29 12 12 = true := by
  decide +kernel

theorem t04_30 : stripOne I mdl 4 30 12 12 = true := by
  decide +kernel

theorem t04_31 : stripOne I mdl 4 31 12 12 = true := by
  decide +kernel

theorem t04_32 : stripOne I mdl 4 32 12 12 = true := by
  decide +kernel

theorem t04_33 : stripOne I mdl 4 33 12 12 = true := by
  decide +kernel

theorem t04_34 : stripOne I mdl 4 34 12 12 = true := by
  decide +kernel

theorem t04_35 : stripOne I mdl 4 35 12 12 = true := by
  decide +kernel

theorem t04_36 : stripOne I mdl 4 36 12 12 = true := by
  decide +kernel

theorem t04_37 : stripOne I mdl 4 37 12 12 = true := by
  decide +kernel

theorem t04_38 : stripOne I mdl 4 38 12 12 = true := by
  decide +kernel

theorem t04_39 : stripOne I mdl 4 39 12 12 = true := by
  decide +kernel

theorem t04_40 : stripOne I mdl 4 40 12 12 = true := by
  decide +kernel

theorem t04_41 : stripOne I mdl 4 41 12 12 = true := by
  decide +kernel

theorem t04_42 : stripOne I mdl 4 42 12 12 = true := by
  decide +kernel

theorem t04_43 : stripOne I mdl 4 43 12 12 = true := by
  decide +kernel

theorem t04_44 : stripOne I mdl 4 44 12 12 = true := by
  decide +kernel

theorem t04_45 : stripOne I mdl 4 45 12 12 = true := by
  decide +kernel

theorem t04_46 : stripOne I mdl 4 46 12 12 = true := by
  decide +kernel

theorem t04_47 : stripOne I mdl 4 47 12 12 = true := by
  decide +kernel

theorem t04_48 : stripOne I mdl 4 48 12 12 = true := by
  decide +kernel

theorem t04_49 : stripOne I mdl 4 49 12 12 = true := by
  decide +kernel

theorem t04_50 : stripOne I mdl 4 50 12 12 = true := by
  decide +kernel

theorem t04_51 : stripOne I mdl 4 51 12 12 = true := by
  decide +kernel

theorem t04_52 : stripOne I mdl 4 52 12 12 = true := by
  decide +kernel

theorem t04_53 : stripOne I mdl 4 53 12 12 = true := by
  decide +kernel

theorem t04_54 : stripOne I mdl 4 54 12 12 = true := by
  decide +kernel

theorem s04 : StripPasses I mdl 4 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t04_00⟩, ⟨_, _, t04_01⟩, ⟨_, _, t04_02⟩, ⟨_, _, t04_03⟩, ⟨_, _, t04_04⟩, ⟨_, _, t04_05⟩, ⟨_, _, t04_06⟩, ⟨_, _, t04_07⟩, ⟨_, _, t04_08⟩, ⟨_, _, t04_09⟩, ⟨_, _, t04_10⟩, ⟨_, _, t04_11⟩, ⟨_, _, t04_12⟩, ⟨_, _, t04_13⟩, ⟨_, _, t04_14⟩, ⟨_, _, t04_15⟩, ⟨_, _, t04_16⟩, ⟨_, _, t04_17⟩, ⟨_, _, t04_18⟩, ⟨_, _, t04_19⟩, ⟨_, _, t04_20⟩, ⟨_, _, t04_21⟩, ⟨_, _, t04_22⟩, ⟨_, _, t04_23⟩, ⟨_, _, t04_24⟩, ⟨_, _, t04_25⟩, ⟨_, _, t04_26⟩, ⟨_, _, t04_27⟩, ⟨_, _, t04_28⟩, ⟨_, _, t04_29⟩, ⟨_, _, t04_30⟩, ⟨_, _, t04_31⟩, ⟨_, _, t04_32⟩, ⟨_, _, t04_33⟩, ⟨_, _, t04_34⟩, ⟨_, _, t04_35⟩, ⟨_, _, t04_36⟩, ⟨_, _, t04_37⟩, ⟨_, _, t04_38⟩, ⟨_, _, t04_39⟩, ⟨_, _, t04_40⟩, ⟨_, _, t04_41⟩, ⟨_, _, t04_42⟩, ⟨_, _, t04_43⟩, ⟨_, _, t04_44⟩, ⟨_, _, t04_45⟩, ⟨_, _, t04_46⟩, ⟨_, _, t04_47⟩, ⟨_, _, t04_48⟩, ⟨_, _, t04_49⟩, ⟨_, _, t04_50⟩, ⟨_, _, t04_51⟩, ⟨_, _, t04_52⟩, ⟨_, _, t04_53⟩, ⟨_, _, t04_54⟩])

end Erdos883.MidCerts.I10000
