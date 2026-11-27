import Erdos883.MidCerts.I10000

/-! Strip box `(9, 9, 19)` on `[10000, 16000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid

theorem t09_00 : stripOne I mdl 9 0 12 12 = true := by
  decide +kernel

theorem t09_01 : stripOne I mdl 9 1 12 12 = true := by
  decide +kernel

theorem t09_02 : stripOne I mdl 9 2 12 12 = true := by
  decide +kernel

theorem t09_03 : stripOne I mdl 9 3 12 12 = true := by
  decide +kernel

theorem t09_04 : stripOne I mdl 9 4 12 12 = true := by
  decide +kernel

theorem t09_05 : stripOne I mdl 9 5 12 12 = true := by
  decide +kernel

theorem t09_06 : stripOne I mdl 9 6 12 12 = true := by
  decide +kernel

theorem t09_07 : stripOne I mdl 9 7 12 12 = true := by
  decide +kernel

theorem t09_08 : stripOne I mdl 9 8 12 12 = true := by
  decide +kernel

theorem t09_09 : stripOne I mdl 9 9 12 12 = true := by
  decide +kernel

theorem t09_10 : stripOne I mdl 9 10 12 12 = true := by
  decide +kernel

theorem t09_11 : stripOne I mdl 9 11 12 12 = true := by
  decide +kernel

theorem t09_12 : stripOne I mdl 9 12 12 12 = true := by
  decide +kernel

theorem t09_13 : stripOne I mdl 9 13 12 12 = true := by
  decide +kernel

theorem t09_14 : stripOne I mdl 9 14 12 12 = true := by
  decide +kernel

theorem t09_15 : stripOne I mdl 9 15 12 12 = true := by
  decide +kernel

theorem t09_16 : stripOne I mdl 9 16 12 12 = true := by
  decide +kernel

theorem t09_17 : stripOne I mdl 9 17 12 12 = true := by
  decide +kernel

theorem t09_18 : stripOne I mdl 9 18 12 12 = true := by
  decide +kernel

theorem t09_19 : stripOne I mdl 9 19 12 12 = true := by
  decide +kernel

theorem t09_20 : stripOne I mdl 9 20 12 12 = true := by
  decide +kernel

theorem t09_21 : stripOne I mdl 9 21 12 12 = true := by
  decide +kernel

theorem t09_22 : stripOne I mdl 9 22 12 12 = true := by
  decide +kernel

theorem t09_23 : stripOne I mdl 9 23 12 12 = true := by
  decide +kernel

theorem t09_24 : stripOne I mdl 9 24 12 12 = true := by
  decide +kernel

theorem t09_25 : stripOne I mdl 9 25 12 12 = true := by
  decide +kernel

theorem t09_26 : stripOne I mdl 9 26 12 12 = true := by
  decide +kernel

theorem t09_27 : stripOne I mdl 9 27 12 12 = true := by
  decide +kernel

theorem t09_28 : stripOne I mdl 9 28 12 12 = true := by
  decide +kernel

theorem t09_29 : stripOne I mdl 9 29 12 12 = true := by
  decide +kernel

theorem t09_30 : stripOne I mdl 9 30 12 12 = true := by
  decide +kernel

theorem t09_31 : stripOne I mdl 9 31 12 12 = true := by
  decide +kernel

theorem t09_32 : stripOne I mdl 9 32 12 12 = true := by
  decide +kernel

theorem t09_33 : stripOne I mdl 9 33 12 12 = true := by
  decide +kernel

theorem t09_34 : stripOne I mdl 9 34 12 12 = true := by
  decide +kernel

theorem t09_35 : stripOne I mdl 9 35 12 12 = true := by
  decide +kernel

theorem t09_36 : stripOne I mdl 9 36 12 12 = true := by
  decide +kernel

theorem t09_37 : stripOne I mdl 9 37 12 12 = true := by
  decide +kernel

theorem t09_38 : stripOne I mdl 9 38 12 12 = true := by
  decide +kernel

theorem t09_39 : stripOne I mdl 9 39 12 12 = true := by
  decide +kernel

theorem t09_40 : stripOne I mdl 9 40 12 12 = true := by
  decide +kernel

theorem t09_41 : stripOne I mdl 9 41 12 12 = true := by
  decide +kernel

theorem t09_42 : stripOne I mdl 9 42 12 12 = true := by
  decide +kernel

theorem t09_43 : stripOne I mdl 9 43 12 12 = true := by
  decide +kernel

theorem t09_44 : stripOne I mdl 9 44 12 12 = true := by
  decide +kernel

theorem t09_45 : stripOne I mdl 9 45 12 12 = true := by
  decide +kernel

theorem t09_46 : stripOne I mdl 9 46 12 12 = true := by
  decide +kernel

theorem t09_47 : stripOne I mdl 9 47 12 12 = true := by
  decide +kernel

theorem t09_48 : stripOne I mdl 9 48 12 12 = true := by
  decide +kernel

theorem t09_49 : stripOne I mdl 9 49 12 12 = true := by
  decide +kernel

theorem t09_50 : stripOne I mdl 9 50 12 12 = true := by
  decide +kernel

theorem t09_51 : stripOne I mdl 9 51 12 12 = true := by
  decide +kernel

theorem t09_52 : stripOne I mdl 9 52 12 12 = true := by
  decide +kernel

theorem t09_53 : stripOne I mdl 9 53 12 12 = true := by
  decide +kernel

theorem t09_54 : stripOne I mdl 9 54 12 12 = true := by
  decide +kernel

theorem s09 : StripPasses I mdl 9 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t09_00⟩, ⟨_, _, t09_01⟩, ⟨_, _, t09_02⟩, ⟨_, _, t09_03⟩, ⟨_, _, t09_04⟩, ⟨_, _, t09_05⟩, ⟨_, _, t09_06⟩, ⟨_, _, t09_07⟩, ⟨_, _, t09_08⟩, ⟨_, _, t09_09⟩, ⟨_, _, t09_10⟩, ⟨_, _, t09_11⟩, ⟨_, _, t09_12⟩, ⟨_, _, t09_13⟩, ⟨_, _, t09_14⟩, ⟨_, _, t09_15⟩, ⟨_, _, t09_16⟩, ⟨_, _, t09_17⟩, ⟨_, _, t09_18⟩, ⟨_, _, t09_19⟩, ⟨_, _, t09_20⟩, ⟨_, _, t09_21⟩, ⟨_, _, t09_22⟩, ⟨_, _, t09_23⟩, ⟨_, _, t09_24⟩, ⟨_, _, t09_25⟩, ⟨_, _, t09_26⟩, ⟨_, _, t09_27⟩, ⟨_, _, t09_28⟩, ⟨_, _, t09_29⟩, ⟨_, _, t09_30⟩, ⟨_, _, t09_31⟩, ⟨_, _, t09_32⟩, ⟨_, _, t09_33⟩, ⟨_, _, t09_34⟩, ⟨_, _, t09_35⟩, ⟨_, _, t09_36⟩, ⟨_, _, t09_37⟩, ⟨_, _, t09_38⟩, ⟨_, _, t09_39⟩, ⟨_, _, t09_40⟩, ⟨_, _, t09_41⟩, ⟨_, _, t09_42⟩, ⟨_, _, t09_43⟩, ⟨_, _, t09_44⟩, ⟨_, _, t09_45⟩, ⟨_, _, t09_46⟩, ⟨_, _, t09_47⟩, ⟨_, _, t09_48⟩, ⟨_, _, t09_49⟩, ⟨_, _, t09_50⟩, ⟨_, _, t09_51⟩, ⟨_, _, t09_52⟩, ⟨_, _, t09_53⟩, ⟨_, _, t09_54⟩])

end Erdos883.MidCerts.I10000
