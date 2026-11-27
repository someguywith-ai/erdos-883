import Erdos883.MidCerts.I33649

/-! Strip box `(1, 1, 19)` on `[33649, 50000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid

theorem t01_00 : stripOne I mdl 1 0 12 12 = true := by
  decide +kernel

theorem t01_01 : stripOne I mdl 1 1 12 12 = true := by
  decide +kernel

theorem t01_02 : stripOne I mdl 1 2 12 12 = true := by
  decide +kernel

theorem t01_03 : stripOne I mdl 1 3 12 12 = true := by
  decide +kernel

theorem t01_04 : stripOne I mdl 1 4 12 12 = true := by
  decide +kernel

theorem t01_05 : stripOne I mdl 1 5 12 12 = true := by
  decide +kernel

theorem t01_06 : stripOne I mdl 1 6 12 12 = true := by
  decide +kernel

theorem t01_07 : stripOne I mdl 1 7 12 12 = true := by
  decide +kernel

theorem t01_08 : stripOne I mdl 1 8 12 12 = true := by
  decide +kernel

theorem t01_09 : stripOne I mdl 1 9 12 12 = true := by
  decide +kernel

theorem t01_10 : stripOne I mdl 1 10 12 12 = true := by
  decide +kernel

theorem t01_11 : stripOne I mdl 1 11 12 12 = true := by
  decide +kernel

theorem t01_12 : stripOne I mdl 1 12 12 12 = true := by
  decide +kernel

theorem t01_13 : stripOne I mdl 1 13 12 12 = true := by
  decide +kernel

theorem t01_14 : stripOne I mdl 1 14 12 12 = true := by
  decide +kernel

theorem t01_15 : stripOne I mdl 1 15 12 12 = true := by
  decide +kernel

theorem t01_16 : stripOne I mdl 1 16 12 12 = true := by
  decide +kernel

theorem t01_17 : stripOne I mdl 1 17 12 12 = true := by
  decide +kernel

theorem t01_18 : stripOne I mdl 1 18 12 12 = true := by
  decide +kernel

theorem t01_19 : stripOne I mdl 1 19 12 12 = true := by
  decide +kernel

theorem t01_20 : stripOne I mdl 1 20 12 12 = true := by
  decide +kernel

theorem t01_21 : stripOne I mdl 1 21 12 12 = true := by
  decide +kernel

theorem t01_22 : stripOne I mdl 1 22 12 12 = true := by
  decide +kernel

theorem t01_23 : stripOne I mdl 1 23 12 12 = true := by
  decide +kernel

theorem t01_24 : stripOne I mdl 1 24 12 12 = true := by
  decide +kernel

theorem t01_25 : stripOne I mdl 1 25 12 12 = true := by
  decide +kernel

theorem t01_26 : stripOne I mdl 1 26 12 12 = true := by
  decide +kernel

theorem t01_27 : stripOne I mdl 1 27 12 12 = true := by
  decide +kernel

theorem t01_28 : stripOne I mdl 1 28 12 12 = true := by
  decide +kernel

theorem t01_29 : stripOne I mdl 1 29 12 12 = true := by
  decide +kernel

theorem t01_30 : stripOne I mdl 1 30 12 12 = true := by
  decide +kernel

theorem t01_31 : stripOne I mdl 1 31 12 12 = true := by
  decide +kernel

theorem t01_32 : stripOne I mdl 1 32 12 12 = true := by
  decide +kernel

theorem t01_33 : stripOne I mdl 1 33 12 12 = true := by
  decide +kernel

theorem t01_34 : stripOne I mdl 1 34 12 12 = true := by
  decide +kernel

theorem t01_35 : stripOne I mdl 1 35 12 12 = true := by
  decide +kernel

theorem t01_36 : stripOne I mdl 1 36 12 12 = true := by
  decide +kernel

theorem t01_37 : stripOne I mdl 1 37 12 12 = true := by
  decide +kernel

theorem t01_38 : stripOne I mdl 1 38 12 12 = true := by
  decide +kernel

theorem t01_39 : stripOne I mdl 1 39 12 12 = true := by
  decide +kernel

theorem t01_40 : stripOne I mdl 1 40 12 12 = true := by
  decide +kernel

theorem t01_41 : stripOne I mdl 1 41 12 12 = true := by
  decide +kernel

theorem t01_42 : stripOne I mdl 1 42 12 12 = true := by
  decide +kernel

theorem t01_43 : stripOne I mdl 1 43 12 12 = true := by
  decide +kernel

theorem t01_44 : stripOne I mdl 1 44 12 12 = true := by
  decide +kernel

theorem t01_45 : stripOne I mdl 1 45 12 12 = true := by
  decide +kernel

theorem t01_46 : stripOne I mdl 1 46 12 12 = true := by
  decide +kernel

theorem t01_47 : stripOne I mdl 1 47 12 12 = true := by
  decide +kernel

theorem t01_48 : stripOne I mdl 1 48 12 12 = true := by
  decide +kernel

theorem t01_49 : stripOne I mdl 1 49 12 12 = true := by
  decide +kernel

theorem t01_50 : stripOne I mdl 1 50 12 12 = true := by
  decide +kernel

theorem t01_51 : stripOne I mdl 1 51 12 12 = true := by
  decide +kernel

theorem t01_52 : stripOne I mdl 1 52 12 12 = true := by
  decide +kernel

theorem t01_53 : stripOne I mdl 1 53 12 12 = true := by
  decide +kernel

theorem t01_54 : stripOne I mdl 1 54 12 12 = true := by
  decide +kernel

theorem s01 : StripPasses I mdl 1 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t01_00⟩, ⟨_, _, t01_01⟩, ⟨_, _, t01_02⟩, ⟨_, _, t01_03⟩, ⟨_, _, t01_04⟩, ⟨_, _, t01_05⟩, ⟨_, _, t01_06⟩, ⟨_, _, t01_07⟩, ⟨_, _, t01_08⟩, ⟨_, _, t01_09⟩, ⟨_, _, t01_10⟩, ⟨_, _, t01_11⟩, ⟨_, _, t01_12⟩, ⟨_, _, t01_13⟩, ⟨_, _, t01_14⟩, ⟨_, _, t01_15⟩, ⟨_, _, t01_16⟩, ⟨_, _, t01_17⟩, ⟨_, _, t01_18⟩, ⟨_, _, t01_19⟩, ⟨_, _, t01_20⟩, ⟨_, _, t01_21⟩, ⟨_, _, t01_22⟩, ⟨_, _, t01_23⟩, ⟨_, _, t01_24⟩, ⟨_, _, t01_25⟩, ⟨_, _, t01_26⟩, ⟨_, _, t01_27⟩, ⟨_, _, t01_28⟩, ⟨_, _, t01_29⟩, ⟨_, _, t01_30⟩, ⟨_, _, t01_31⟩, ⟨_, _, t01_32⟩, ⟨_, _, t01_33⟩, ⟨_, _, t01_34⟩, ⟨_, _, t01_35⟩, ⟨_, _, t01_36⟩, ⟨_, _, t01_37⟩, ⟨_, _, t01_38⟩, ⟨_, _, t01_39⟩, ⟨_, _, t01_40⟩, ⟨_, _, t01_41⟩, ⟨_, _, t01_42⟩, ⟨_, _, t01_43⟩, ⟨_, _, t01_44⟩, ⟨_, _, t01_45⟩, ⟨_, _, t01_46⟩, ⟨_, _, t01_47⟩, ⟨_, _, t01_48⟩, ⟨_, _, t01_49⟩, ⟨_, _, t01_50⟩, ⟨_, _, t01_51⟩, ⟨_, _, t01_52⟩, ⟨_, _, t01_53⟩, ⟨_, _, t01_54⟩])

end Erdos883.MidCerts.I33649
