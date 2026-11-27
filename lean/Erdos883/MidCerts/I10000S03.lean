import Erdos883.MidCerts.I10000

/-! Strip box `(3, 3, 19)` on `[10000, 16000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid

theorem t03_00 : stripOne I mdl 3 0 12 12 = true := by
  decide +kernel

theorem t03_01 : stripOne I mdl 3 1 12 12 = true := by
  decide +kernel

theorem t03_02 : stripOne I mdl 3 2 12 12 = true := by
  decide +kernel

theorem t03_03 : stripOne I mdl 3 3 12 12 = true := by
  decide +kernel

theorem t03_04 : stripOne I mdl 3 4 12 12 = true := by
  decide +kernel

theorem t03_05 : stripOne I mdl 3 5 12 12 = true := by
  decide +kernel

theorem t03_06 : stripOne I mdl 3 6 12 12 = true := by
  decide +kernel

theorem t03_07 : stripOne I mdl 3 7 12 12 = true := by
  decide +kernel

theorem t03_08 : stripOne I mdl 3 8 12 12 = true := by
  decide +kernel

theorem t03_09 : stripOne I mdl 3 9 12 12 = true := by
  decide +kernel

theorem t03_10 : stripOne I mdl 3 10 12 12 = true := by
  decide +kernel

theorem t03_11 : stripOne I mdl 3 11 12 12 = true := by
  decide +kernel

theorem t03_12 : stripOne I mdl 3 12 12 12 = true := by
  decide +kernel

theorem t03_13 : stripOne I mdl 3 13 12 12 = true := by
  decide +kernel

theorem t03_14 : stripOne I mdl 3 14 12 12 = true := by
  decide +kernel

theorem t03_15 : stripOne I mdl 3 15 12 12 = true := by
  decide +kernel

theorem t03_16 : stripOne I mdl 3 16 12 12 = true := by
  decide +kernel

theorem t03_17 : stripOne I mdl 3 17 12 12 = true := by
  decide +kernel

theorem t03_18 : stripOne I mdl 3 18 12 12 = true := by
  decide +kernel

theorem t03_19 : stripOne I mdl 3 19 12 12 = true := by
  decide +kernel

theorem t03_20 : stripOne I mdl 3 20 12 12 = true := by
  decide +kernel

theorem t03_21 : stripOne I mdl 3 21 12 12 = true := by
  decide +kernel

theorem t03_22 : stripOne I mdl 3 22 12 12 = true := by
  decide +kernel

theorem t03_23 : stripOne I mdl 3 23 12 12 = true := by
  decide +kernel

theorem t03_24 : stripOne I mdl 3 24 12 12 = true := by
  decide +kernel

theorem t03_25 : stripOne I mdl 3 25 12 12 = true := by
  decide +kernel

theorem t03_26 : stripOne I mdl 3 26 12 12 = true := by
  decide +kernel

theorem t03_27 : stripOne I mdl 3 27 12 12 = true := by
  decide +kernel

theorem t03_28 : stripOne I mdl 3 28 12 12 = true := by
  decide +kernel

theorem t03_29 : stripOne I mdl 3 29 12 12 = true := by
  decide +kernel

theorem t03_30 : stripOne I mdl 3 30 12 12 = true := by
  decide +kernel

theorem t03_31 : stripOne I mdl 3 31 12 12 = true := by
  decide +kernel

theorem t03_32 : stripOne I mdl 3 32 12 12 = true := by
  decide +kernel

theorem t03_33 : stripOne I mdl 3 33 12 12 = true := by
  decide +kernel

theorem t03_34 : stripOne I mdl 3 34 12 12 = true := by
  decide +kernel

theorem t03_35 : stripOne I mdl 3 35 12 12 = true := by
  decide +kernel

theorem t03_36 : stripOne I mdl 3 36 12 12 = true := by
  decide +kernel

theorem t03_37 : stripOne I mdl 3 37 12 12 = true := by
  decide +kernel

theorem t03_38 : stripOne I mdl 3 38 12 12 = true := by
  decide +kernel

theorem t03_39 : stripOne I mdl 3 39 12 12 = true := by
  decide +kernel

theorem t03_40 : stripOne I mdl 3 40 12 12 = true := by
  decide +kernel

theorem t03_41 : stripOne I mdl 3 41 12 12 = true := by
  decide +kernel

theorem t03_42 : stripOne I mdl 3 42 12 12 = true := by
  decide +kernel

theorem t03_43 : stripOne I mdl 3 43 12 12 = true := by
  decide +kernel

theorem t03_44 : stripOne I mdl 3 44 12 12 = true := by
  decide +kernel

theorem t03_45 : stripOne I mdl 3 45 12 12 = true := by
  decide +kernel

theorem t03_46 : stripOne I mdl 3 46 12 12 = true := by
  decide +kernel

theorem t03_47 : stripOne I mdl 3 47 12 12 = true := by
  decide +kernel

theorem t03_48 : stripOne I mdl 3 48 12 12 = true := by
  decide +kernel

theorem t03_49 : stripOne I mdl 3 49 12 12 = true := by
  decide +kernel

theorem t03_50 : stripOne I mdl 3 50 12 12 = true := by
  decide +kernel

theorem t03_51 : stripOne I mdl 3 51 12 12 = true := by
  decide +kernel

theorem t03_52 : stripOne I mdl 3 52 12 12 = true := by
  decide +kernel

theorem t03_53 : stripOne I mdl 3 53 12 12 = true := by
  decide +kernel

theorem t03_54 : stripOne I mdl 3 54 12 12 = true := by
  decide +kernel

theorem s03 : StripPasses I mdl 3 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t03_00⟩, ⟨_, _, t03_01⟩, ⟨_, _, t03_02⟩, ⟨_, _, t03_03⟩, ⟨_, _, t03_04⟩, ⟨_, _, t03_05⟩, ⟨_, _, t03_06⟩, ⟨_, _, t03_07⟩, ⟨_, _, t03_08⟩, ⟨_, _, t03_09⟩, ⟨_, _, t03_10⟩, ⟨_, _, t03_11⟩, ⟨_, _, t03_12⟩, ⟨_, _, t03_13⟩, ⟨_, _, t03_14⟩, ⟨_, _, t03_15⟩, ⟨_, _, t03_16⟩, ⟨_, _, t03_17⟩, ⟨_, _, t03_18⟩, ⟨_, _, t03_19⟩, ⟨_, _, t03_20⟩, ⟨_, _, t03_21⟩, ⟨_, _, t03_22⟩, ⟨_, _, t03_23⟩, ⟨_, _, t03_24⟩, ⟨_, _, t03_25⟩, ⟨_, _, t03_26⟩, ⟨_, _, t03_27⟩, ⟨_, _, t03_28⟩, ⟨_, _, t03_29⟩, ⟨_, _, t03_30⟩, ⟨_, _, t03_31⟩, ⟨_, _, t03_32⟩, ⟨_, _, t03_33⟩, ⟨_, _, t03_34⟩, ⟨_, _, t03_35⟩, ⟨_, _, t03_36⟩, ⟨_, _, t03_37⟩, ⟨_, _, t03_38⟩, ⟨_, _, t03_39⟩, ⟨_, _, t03_40⟩, ⟨_, _, t03_41⟩, ⟨_, _, t03_42⟩, ⟨_, _, t03_43⟩, ⟨_, _, t03_44⟩, ⟨_, _, t03_45⟩, ⟨_, _, t03_46⟩, ⟨_, _, t03_47⟩, ⟨_, _, t03_48⟩, ⟨_, _, t03_49⟩, ⟨_, _, t03_50⟩, ⟨_, _, t03_51⟩, ⟨_, _, t03_52⟩, ⟨_, _, t03_53⟩, ⟨_, _, t03_54⟩])

end Erdos883.MidCerts.I10000
