import Erdos883.MidCerts.I33649

/-! Strip box `(13, 13, 19)` on `[33649, 50000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid

theorem t13_00 : stripOne I mdl 13 0 12 12 = true := by
  decide +kernel

theorem t13_01 : stripOne I mdl 13 1 12 12 = true := by
  decide +kernel

theorem t13_02 : stripOne I mdl 13 2 12 12 = true := by
  decide +kernel

theorem t13_03 : stripOne I mdl 13 3 12 12 = true := by
  decide +kernel

theorem t13_04 : stripOne I mdl 13 4 12 12 = true := by
  decide +kernel

theorem t13_05 : stripOne I mdl 13 5 12 12 = true := by
  decide +kernel

theorem t13_06 : stripOne I mdl 13 6 12 12 = true := by
  decide +kernel

theorem t13_07 : stripOne I mdl 13 7 12 12 = true := by
  decide +kernel

theorem t13_08 : stripOne I mdl 13 8 12 12 = true := by
  decide +kernel

theorem t13_09 : stripOne I mdl 13 9 12 12 = true := by
  decide +kernel

theorem t13_10 : stripOne I mdl 13 10 12 12 = true := by
  decide +kernel

theorem t13_11 : stripOne I mdl 13 11 12 12 = true := by
  decide +kernel

theorem t13_12 : stripOne I mdl 13 12 12 12 = true := by
  decide +kernel

theorem t13_13 : stripOne I mdl 13 13 12 12 = true := by
  decide +kernel

theorem t13_14 : stripOne I mdl 13 14 12 12 = true := by
  decide +kernel

theorem t13_15 : stripOne I mdl 13 15 12 12 = true := by
  decide +kernel

theorem t13_16 : stripOne I mdl 13 16 12 12 = true := by
  decide +kernel

theorem t13_17 : stripOne I mdl 13 17 12 12 = true := by
  decide +kernel

theorem t13_18 : stripOne I mdl 13 18 12 12 = true := by
  decide +kernel

theorem t13_19 : stripOne I mdl 13 19 12 12 = true := by
  decide +kernel

theorem t13_20 : stripOne I mdl 13 20 12 12 = true := by
  decide +kernel

theorem t13_21 : stripOne I mdl 13 21 12 12 = true := by
  decide +kernel

theorem t13_22 : stripOne I mdl 13 22 12 12 = true := by
  decide +kernel

theorem t13_23 : stripOne I mdl 13 23 12 12 = true := by
  decide +kernel

theorem t13_24 : stripOne I mdl 13 24 12 12 = true := by
  decide +kernel

theorem t13_25 : stripOne I mdl 13 25 12 12 = true := by
  decide +kernel

theorem t13_26 : stripOne I mdl 13 26 12 12 = true := by
  decide +kernel

theorem t13_27 : stripOne I mdl 13 27 12 12 = true := by
  decide +kernel

theorem t13_28 : stripOne I mdl 13 28 12 12 = true := by
  decide +kernel

theorem t13_29 : stripOne I mdl 13 29 12 12 = true := by
  decide +kernel

theorem t13_30 : stripOne I mdl 13 30 12 12 = true := by
  decide +kernel

theorem t13_31 : stripOne I mdl 13 31 12 12 = true := by
  decide +kernel

theorem t13_32 : stripOne I mdl 13 32 12 12 = true := by
  decide +kernel

theorem t13_33 : stripOne I mdl 13 33 12 12 = true := by
  decide +kernel

theorem t13_34 : stripOne I mdl 13 34 12 12 = true := by
  decide +kernel

theorem t13_35 : stripOne I mdl 13 35 12 12 = true := by
  decide +kernel

theorem t13_36 : stripOne I mdl 13 36 12 12 = true := by
  decide +kernel

theorem t13_37 : stripOne I mdl 13 37 12 12 = true := by
  decide +kernel

theorem t13_38 : stripOne I mdl 13 38 12 12 = true := by
  decide +kernel

theorem t13_39 : stripOne I mdl 13 39 12 12 = true := by
  decide +kernel

theorem t13_40 : stripOne I mdl 13 40 12 12 = true := by
  decide +kernel

theorem t13_41 : stripOne I mdl 13 41 12 12 = true := by
  decide +kernel

theorem t13_42 : stripOne I mdl 13 42 12 12 = true := by
  decide +kernel

theorem t13_43 : stripOne I mdl 13 43 12 12 = true := by
  decide +kernel

theorem t13_44 : stripOne I mdl 13 44 12 12 = true := by
  decide +kernel

theorem t13_45 : stripOne I mdl 13 45 12 12 = true := by
  decide +kernel

theorem t13_46 : stripOne I mdl 13 46 12 12 = true := by
  decide +kernel

theorem t13_47 : stripOne I mdl 13 47 12 12 = true := by
  decide +kernel

theorem t13_48 : stripOne I mdl 13 48 12 12 = true := by
  decide +kernel

theorem t13_49 : stripOne I mdl 13 49 12 12 = true := by
  decide +kernel

theorem t13_50 : stripOne I mdl 13 50 12 12 = true := by
  decide +kernel

theorem t13_51 : stripOne I mdl 13 51 12 12 = true := by
  decide +kernel

theorem t13_52 : stripOne I mdl 13 52 12 12 = true := by
  decide +kernel

theorem t13_53 : stripOne I mdl 13 53 12 12 = true := by
  decide +kernel

theorem t13_54 : stripOne I mdl 13 54 12 12 = true := by
  decide +kernel

theorem s13 : StripPasses I mdl 13 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t13_00⟩, ⟨_, _, t13_01⟩, ⟨_, _, t13_02⟩, ⟨_, _, t13_03⟩, ⟨_, _, t13_04⟩, ⟨_, _, t13_05⟩, ⟨_, _, t13_06⟩, ⟨_, _, t13_07⟩, ⟨_, _, t13_08⟩, ⟨_, _, t13_09⟩, ⟨_, _, t13_10⟩, ⟨_, _, t13_11⟩, ⟨_, _, t13_12⟩, ⟨_, _, t13_13⟩, ⟨_, _, t13_14⟩, ⟨_, _, t13_15⟩, ⟨_, _, t13_16⟩, ⟨_, _, t13_17⟩, ⟨_, _, t13_18⟩, ⟨_, _, t13_19⟩, ⟨_, _, t13_20⟩, ⟨_, _, t13_21⟩, ⟨_, _, t13_22⟩, ⟨_, _, t13_23⟩, ⟨_, _, t13_24⟩, ⟨_, _, t13_25⟩, ⟨_, _, t13_26⟩, ⟨_, _, t13_27⟩, ⟨_, _, t13_28⟩, ⟨_, _, t13_29⟩, ⟨_, _, t13_30⟩, ⟨_, _, t13_31⟩, ⟨_, _, t13_32⟩, ⟨_, _, t13_33⟩, ⟨_, _, t13_34⟩, ⟨_, _, t13_35⟩, ⟨_, _, t13_36⟩, ⟨_, _, t13_37⟩, ⟨_, _, t13_38⟩, ⟨_, _, t13_39⟩, ⟨_, _, t13_40⟩, ⟨_, _, t13_41⟩, ⟨_, _, t13_42⟩, ⟨_, _, t13_43⟩, ⟨_, _, t13_44⟩, ⟨_, _, t13_45⟩, ⟨_, _, t13_46⟩, ⟨_, _, t13_47⟩, ⟨_, _, t13_48⟩, ⟨_, _, t13_49⟩, ⟨_, _, t13_50⟩, ⟨_, _, t13_51⟩, ⟨_, _, t13_52⟩, ⟨_, _, t13_53⟩, ⟨_, _, t13_54⟩])

end Erdos883.MidCerts.I33649
