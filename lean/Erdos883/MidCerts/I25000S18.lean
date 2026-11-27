import Erdos883.MidCerts.I25000

/-! Strip box `(18, 18, 19)` on `[25000, 33648]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid

theorem t18_00 : stripOne I mdl 18 0 12 12 = true := by
  decide +kernel

theorem t18_01 : stripOne I mdl 18 1 12 12 = true := by
  decide +kernel

theorem t18_02 : stripOne I mdl 18 2 12 12 = true := by
  decide +kernel

theorem t18_03 : stripOne I mdl 18 3 12 12 = true := by
  decide +kernel

theorem t18_04 : stripOne I mdl 18 4 12 12 = true := by
  decide +kernel

theorem t18_05 : stripOne I mdl 18 5 12 12 = true := by
  decide +kernel

theorem t18_06 : stripOne I mdl 18 6 12 12 = true := by
  decide +kernel

theorem t18_07 : stripOne I mdl 18 7 12 12 = true := by
  decide +kernel

theorem t18_08 : stripOne I mdl 18 8 12 12 = true := by
  decide +kernel

theorem t18_09 : stripOne I mdl 18 9 12 12 = true := by
  decide +kernel

theorem t18_10 : stripOne I mdl 18 10 12 12 = true := by
  decide +kernel

theorem t18_11 : stripOne I mdl 18 11 12 12 = true := by
  decide +kernel

theorem t18_12 : stripOne I mdl 18 12 12 12 = true := by
  decide +kernel

theorem t18_13 : stripOne I mdl 18 13 12 12 = true := by
  decide +kernel

theorem t18_14 : stripOne I mdl 18 14 12 12 = true := by
  decide +kernel

theorem t18_15 : stripOne I mdl 18 15 12 12 = true := by
  decide +kernel

theorem t18_16 : stripOne I mdl 18 16 12 12 = true := by
  decide +kernel

theorem t18_17 : stripOne I mdl 18 17 12 12 = true := by
  decide +kernel

theorem t18_18 : stripOne I mdl 18 18 12 12 = true := by
  decide +kernel

theorem t18_19 : stripOne I mdl 18 19 12 12 = true := by
  decide +kernel

theorem t18_20 : stripOne I mdl 18 20 12 12 = true := by
  decide +kernel

theorem t18_21 : stripOne I mdl 18 21 12 12 = true := by
  decide +kernel

theorem t18_22 : stripOne I mdl 18 22 12 12 = true := by
  decide +kernel

theorem t18_23 : stripOne I mdl 18 23 12 12 = true := by
  decide +kernel

theorem t18_24 : stripOne I mdl 18 24 12 12 = true := by
  decide +kernel

theorem t18_25 : stripOne I mdl 18 25 12 12 = true := by
  decide +kernel

theorem t18_26 : stripOne I mdl 18 26 12 12 = true := by
  decide +kernel

theorem t18_27 : stripOne I mdl 18 27 12 12 = true := by
  decide +kernel

theorem t18_28 : stripOne I mdl 18 28 12 12 = true := by
  decide +kernel

theorem t18_29 : stripOne I mdl 18 29 12 12 = true := by
  decide +kernel

theorem t18_30 : stripOne I mdl 18 30 12 12 = true := by
  decide +kernel

theorem t18_31 : stripOne I mdl 18 31 12 12 = true := by
  decide +kernel

theorem t18_32 : stripOne I mdl 18 32 12 12 = true := by
  decide +kernel

theorem t18_33 : stripOne I mdl 18 33 12 12 = true := by
  decide +kernel

theorem t18_34 : stripOne I mdl 18 34 12 12 = true := by
  decide +kernel

theorem t18_35 : stripOne I mdl 18 35 12 12 = true := by
  decide +kernel

theorem t18_36 : stripOne I mdl 18 36 12 12 = true := by
  decide +kernel

theorem t18_37 : stripOne I mdl 18 37 12 12 = true := by
  decide +kernel

theorem t18_38 : stripOne I mdl 18 38 12 12 = true := by
  decide +kernel

theorem t18_39 : stripOne I mdl 18 39 12 12 = true := by
  decide +kernel

theorem t18_40 : stripOne I mdl 18 40 12 12 = true := by
  decide +kernel

theorem t18_41 : stripOne I mdl 18 41 12 12 = true := by
  decide +kernel

theorem t18_42 : stripOne I mdl 18 42 12 12 = true := by
  decide +kernel

theorem t18_43 : stripOne I mdl 18 43 12 12 = true := by
  decide +kernel

theorem t18_44 : stripOne I mdl 18 44 12 12 = true := by
  decide +kernel

theorem t18_45 : stripOne I mdl 18 45 12 12 = true := by
  decide +kernel

theorem t18_46 : stripOne I mdl 18 46 12 12 = true := by
  decide +kernel

theorem t18_47 : stripOne I mdl 18 47 12 12 = true := by
  decide +kernel

theorem t18_48 : stripOne I mdl 18 48 12 12 = true := by
  decide +kernel

theorem t18_49 : stripOne I mdl 18 49 12 12 = true := by
  decide +kernel

theorem t18_50 : stripOne I mdl 18 50 12 12 = true := by
  decide +kernel

theorem t18_51 : stripOne I mdl 18 51 12 12 = true := by
  decide +kernel

theorem t18_52 : stripOne I mdl 18 52 12 12 = true := by
  decide +kernel

theorem t18_53 : stripOne I mdl 18 53 12 12 = true := by
  decide +kernel

theorem t18_54 : stripOne I mdl 18 54 12 12 = true := by
  decide +kernel

theorem s18 : StripPasses I mdl 18 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t18_00⟩, ⟨_, _, t18_01⟩, ⟨_, _, t18_02⟩, ⟨_, _, t18_03⟩, ⟨_, _, t18_04⟩, ⟨_, _, t18_05⟩, ⟨_, _, t18_06⟩, ⟨_, _, t18_07⟩, ⟨_, _, t18_08⟩, ⟨_, _, t18_09⟩, ⟨_, _, t18_10⟩, ⟨_, _, t18_11⟩, ⟨_, _, t18_12⟩, ⟨_, _, t18_13⟩, ⟨_, _, t18_14⟩, ⟨_, _, t18_15⟩, ⟨_, _, t18_16⟩, ⟨_, _, t18_17⟩, ⟨_, _, t18_18⟩, ⟨_, _, t18_19⟩, ⟨_, _, t18_20⟩, ⟨_, _, t18_21⟩, ⟨_, _, t18_22⟩, ⟨_, _, t18_23⟩, ⟨_, _, t18_24⟩, ⟨_, _, t18_25⟩, ⟨_, _, t18_26⟩, ⟨_, _, t18_27⟩, ⟨_, _, t18_28⟩, ⟨_, _, t18_29⟩, ⟨_, _, t18_30⟩, ⟨_, _, t18_31⟩, ⟨_, _, t18_32⟩, ⟨_, _, t18_33⟩, ⟨_, _, t18_34⟩, ⟨_, _, t18_35⟩, ⟨_, _, t18_36⟩, ⟨_, _, t18_37⟩, ⟨_, _, t18_38⟩, ⟨_, _, t18_39⟩, ⟨_, _, t18_40⟩, ⟨_, _, t18_41⟩, ⟨_, _, t18_42⟩, ⟨_, _, t18_43⟩, ⟨_, _, t18_44⟩, ⟨_, _, t18_45⟩, ⟨_, _, t18_46⟩, ⟨_, _, t18_47⟩, ⟨_, _, t18_48⟩, ⟨_, _, t18_49⟩, ⟨_, _, t18_50⟩, ⟨_, _, t18_51⟩, ⟨_, _, t18_52⟩, ⟨_, _, t18_53⟩, ⟨_, _, t18_54⟩])

end Erdos883.MidCerts.I25000
