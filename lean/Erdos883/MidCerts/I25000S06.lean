import Erdos883.MidCerts.I25000

/-! Strip box `(6, 6, 19)` on `[25000, 33648]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid

theorem t06_00 : stripOne I mdl 6 0 12 12 = true := by
  decide +kernel

theorem t06_01 : stripOne I mdl 6 1 12 12 = true := by
  decide +kernel

theorem t06_02 : stripOne I mdl 6 2 12 12 = true := by
  decide +kernel

theorem t06_03 : stripOne I mdl 6 3 12 12 = true := by
  decide +kernel

theorem t06_04 : stripOne I mdl 6 4 12 12 = true := by
  decide +kernel

theorem t06_05 : stripOne I mdl 6 5 12 12 = true := by
  decide +kernel

theorem t06_06 : stripOne I mdl 6 6 12 12 = true := by
  decide +kernel

theorem t06_07 : stripOne I mdl 6 7 12 12 = true := by
  decide +kernel

theorem t06_08 : stripOne I mdl 6 8 12 12 = true := by
  decide +kernel

theorem t06_09 : stripOne I mdl 6 9 12 12 = true := by
  decide +kernel

theorem t06_10 : stripOne I mdl 6 10 12 12 = true := by
  decide +kernel

theorem t06_11 : stripOne I mdl 6 11 12 12 = true := by
  decide +kernel

theorem t06_12 : stripOne I mdl 6 12 12 12 = true := by
  decide +kernel

theorem t06_13 : stripOne I mdl 6 13 12 12 = true := by
  decide +kernel

theorem t06_14 : stripOne I mdl 6 14 12 12 = true := by
  decide +kernel

theorem t06_15 : stripOne I mdl 6 15 12 12 = true := by
  decide +kernel

theorem t06_16 : stripOne I mdl 6 16 12 12 = true := by
  decide +kernel

theorem t06_17 : stripOne I mdl 6 17 12 12 = true := by
  decide +kernel

theorem t06_18 : stripOne I mdl 6 18 12 12 = true := by
  decide +kernel

theorem t06_19 : stripOne I mdl 6 19 12 12 = true := by
  decide +kernel

theorem t06_20 : stripOne I mdl 6 20 12 12 = true := by
  decide +kernel

theorem t06_21 : stripOne I mdl 6 21 12 12 = true := by
  decide +kernel

theorem t06_22 : stripOne I mdl 6 22 12 12 = true := by
  decide +kernel

theorem t06_23 : stripOne I mdl 6 23 12 12 = true := by
  decide +kernel

theorem t06_24 : stripOne I mdl 6 24 12 12 = true := by
  decide +kernel

theorem t06_25 : stripOne I mdl 6 25 12 12 = true := by
  decide +kernel

theorem t06_26 : stripOne I mdl 6 26 12 12 = true := by
  decide +kernel

theorem t06_27 : stripOne I mdl 6 27 12 12 = true := by
  decide +kernel

theorem t06_28 : stripOne I mdl 6 28 12 12 = true := by
  decide +kernel

theorem t06_29 : stripOne I mdl 6 29 12 12 = true := by
  decide +kernel

theorem t06_30 : stripOne I mdl 6 30 12 12 = true := by
  decide +kernel

theorem t06_31 : stripOne I mdl 6 31 12 12 = true := by
  decide +kernel

theorem t06_32 : stripOne I mdl 6 32 12 12 = true := by
  decide +kernel

theorem t06_33 : stripOne I mdl 6 33 12 12 = true := by
  decide +kernel

theorem t06_34 : stripOne I mdl 6 34 12 12 = true := by
  decide +kernel

theorem t06_35 : stripOne I mdl 6 35 12 12 = true := by
  decide +kernel

theorem t06_36 : stripOne I mdl 6 36 12 12 = true := by
  decide +kernel

theorem t06_37 : stripOne I mdl 6 37 12 12 = true := by
  decide +kernel

theorem t06_38 : stripOne I mdl 6 38 12 12 = true := by
  decide +kernel

theorem t06_39 : stripOne I mdl 6 39 12 12 = true := by
  decide +kernel

theorem t06_40 : stripOne I mdl 6 40 12 12 = true := by
  decide +kernel

theorem t06_41 : stripOne I mdl 6 41 12 12 = true := by
  decide +kernel

theorem t06_42 : stripOne I mdl 6 42 12 12 = true := by
  decide +kernel

theorem t06_43 : stripOne I mdl 6 43 12 12 = true := by
  decide +kernel

theorem t06_44 : stripOne I mdl 6 44 12 12 = true := by
  decide +kernel

theorem t06_45 : stripOne I mdl 6 45 12 12 = true := by
  decide +kernel

theorem t06_46 : stripOne I mdl 6 46 12 12 = true := by
  decide +kernel

theorem t06_47 : stripOne I mdl 6 47 12 12 = true := by
  decide +kernel

theorem t06_48 : stripOne I mdl 6 48 12 12 = true := by
  decide +kernel

theorem t06_49 : stripOne I mdl 6 49 12 12 = true := by
  decide +kernel

theorem t06_50 : stripOne I mdl 6 50 12 12 = true := by
  decide +kernel

theorem t06_51 : stripOne I mdl 6 51 12 12 = true := by
  decide +kernel

theorem t06_52 : stripOne I mdl 6 52 12 12 = true := by
  decide +kernel

theorem t06_53 : stripOne I mdl 6 53 12 12 = true := by
  decide +kernel

theorem t06_54 : stripOne I mdl 6 54 12 12 = true := by
  decide +kernel

theorem s06 : StripPasses I mdl 6 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t06_00⟩, ⟨_, _, t06_01⟩, ⟨_, _, t06_02⟩, ⟨_, _, t06_03⟩, ⟨_, _, t06_04⟩, ⟨_, _, t06_05⟩, ⟨_, _, t06_06⟩, ⟨_, _, t06_07⟩, ⟨_, _, t06_08⟩, ⟨_, _, t06_09⟩, ⟨_, _, t06_10⟩, ⟨_, _, t06_11⟩, ⟨_, _, t06_12⟩, ⟨_, _, t06_13⟩, ⟨_, _, t06_14⟩, ⟨_, _, t06_15⟩, ⟨_, _, t06_16⟩, ⟨_, _, t06_17⟩, ⟨_, _, t06_18⟩, ⟨_, _, t06_19⟩, ⟨_, _, t06_20⟩, ⟨_, _, t06_21⟩, ⟨_, _, t06_22⟩, ⟨_, _, t06_23⟩, ⟨_, _, t06_24⟩, ⟨_, _, t06_25⟩, ⟨_, _, t06_26⟩, ⟨_, _, t06_27⟩, ⟨_, _, t06_28⟩, ⟨_, _, t06_29⟩, ⟨_, _, t06_30⟩, ⟨_, _, t06_31⟩, ⟨_, _, t06_32⟩, ⟨_, _, t06_33⟩, ⟨_, _, t06_34⟩, ⟨_, _, t06_35⟩, ⟨_, _, t06_36⟩, ⟨_, _, t06_37⟩, ⟨_, _, t06_38⟩, ⟨_, _, t06_39⟩, ⟨_, _, t06_40⟩, ⟨_, _, t06_41⟩, ⟨_, _, t06_42⟩, ⟨_, _, t06_43⟩, ⟨_, _, t06_44⟩, ⟨_, _, t06_45⟩, ⟨_, _, t06_46⟩, ⟨_, _, t06_47⟩, ⟨_, _, t06_48⟩, ⟨_, _, t06_49⟩, ⟨_, _, t06_50⟩, ⟨_, _, t06_51⟩, ⟨_, _, t06_52⟩, ⟨_, _, t06_53⟩, ⟨_, _, t06_54⟩])

end Erdos883.MidCerts.I25000
