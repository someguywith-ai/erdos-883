import Erdos883.MidCerts.I33649

/-! Strip box `(5, 5, 19)` on `[33649, 50000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid

theorem t05_00 : stripOne I mdl 5 0 12 12 = true := by
  decide +kernel

theorem t05_01 : stripOne I mdl 5 1 12 12 = true := by
  decide +kernel

theorem t05_02 : stripOne I mdl 5 2 12 12 = true := by
  decide +kernel

theorem t05_03 : stripOne I mdl 5 3 12 12 = true := by
  decide +kernel

theorem t05_04 : stripOne I mdl 5 4 12 12 = true := by
  decide +kernel

theorem t05_05 : stripOne I mdl 5 5 12 12 = true := by
  decide +kernel

theorem t05_06 : stripOne I mdl 5 6 12 12 = true := by
  decide +kernel

theorem t05_07 : stripOne I mdl 5 7 12 12 = true := by
  decide +kernel

theorem t05_08 : stripOne I mdl 5 8 12 12 = true := by
  decide +kernel

theorem t05_09 : stripOne I mdl 5 9 12 12 = true := by
  decide +kernel

theorem t05_10 : stripOne I mdl 5 10 12 12 = true := by
  decide +kernel

theorem t05_11 : stripOne I mdl 5 11 12 12 = true := by
  decide +kernel

theorem t05_12 : stripOne I mdl 5 12 12 12 = true := by
  decide +kernel

theorem t05_13 : stripOne I mdl 5 13 12 12 = true := by
  decide +kernel

theorem t05_14 : stripOne I mdl 5 14 12 12 = true := by
  decide +kernel

theorem t05_15 : stripOne I mdl 5 15 12 12 = true := by
  decide +kernel

theorem t05_16 : stripOne I mdl 5 16 12 12 = true := by
  decide +kernel

theorem t05_17 : stripOne I mdl 5 17 12 12 = true := by
  decide +kernel

theorem t05_18 : stripOne I mdl 5 18 12 12 = true := by
  decide +kernel

theorem t05_19 : stripOne I mdl 5 19 12 12 = true := by
  decide +kernel

theorem t05_20 : stripOne I mdl 5 20 12 12 = true := by
  decide +kernel

theorem t05_21 : stripOne I mdl 5 21 12 12 = true := by
  decide +kernel

theorem t05_22 : stripOne I mdl 5 22 12 12 = true := by
  decide +kernel

theorem t05_23 : stripOne I mdl 5 23 12 12 = true := by
  decide +kernel

theorem t05_24 : stripOne I mdl 5 24 12 12 = true := by
  decide +kernel

theorem t05_25 : stripOne I mdl 5 25 12 12 = true := by
  decide +kernel

theorem t05_26 : stripOne I mdl 5 26 12 12 = true := by
  decide +kernel

theorem t05_27 : stripOne I mdl 5 27 12 12 = true := by
  decide +kernel

theorem t05_28 : stripOne I mdl 5 28 12 12 = true := by
  decide +kernel

theorem t05_29 : stripOne I mdl 5 29 12 12 = true := by
  decide +kernel

theorem t05_30 : stripOne I mdl 5 30 12 12 = true := by
  decide +kernel

theorem t05_31 : stripOne I mdl 5 31 12 12 = true := by
  decide +kernel

theorem t05_32 : stripOne I mdl 5 32 12 12 = true := by
  decide +kernel

theorem t05_33 : stripOne I mdl 5 33 12 12 = true := by
  decide +kernel

theorem t05_34 : stripOne I mdl 5 34 12 12 = true := by
  decide +kernel

theorem t05_35 : stripOne I mdl 5 35 12 12 = true := by
  decide +kernel

theorem t05_36 : stripOne I mdl 5 36 12 12 = true := by
  decide +kernel

theorem t05_37 : stripOne I mdl 5 37 12 12 = true := by
  decide +kernel

theorem t05_38 : stripOne I mdl 5 38 12 12 = true := by
  decide +kernel

theorem t05_39 : stripOne I mdl 5 39 12 12 = true := by
  decide +kernel

theorem t05_40 : stripOne I mdl 5 40 12 12 = true := by
  decide +kernel

theorem t05_41 : stripOne I mdl 5 41 12 12 = true := by
  decide +kernel

theorem t05_42 : stripOne I mdl 5 42 12 12 = true := by
  decide +kernel

theorem t05_43 : stripOne I mdl 5 43 12 12 = true := by
  decide +kernel

theorem t05_44 : stripOne I mdl 5 44 12 12 = true := by
  decide +kernel

theorem t05_45 : stripOne I mdl 5 45 12 12 = true := by
  decide +kernel

theorem t05_46 : stripOne I mdl 5 46 12 12 = true := by
  decide +kernel

theorem t05_47 : stripOne I mdl 5 47 12 12 = true := by
  decide +kernel

theorem t05_48 : stripOne I mdl 5 48 12 12 = true := by
  decide +kernel

theorem t05_49 : stripOne I mdl 5 49 12 12 = true := by
  decide +kernel

theorem t05_50 : stripOne I mdl 5 50 12 12 = true := by
  decide +kernel

theorem t05_51 : stripOne I mdl 5 51 12 12 = true := by
  decide +kernel

theorem t05_52 : stripOne I mdl 5 52 12 12 = true := by
  decide +kernel

theorem t05_53 : stripOne I mdl 5 53 12 12 = true := by
  decide +kernel

theorem t05_54 : stripOne I mdl 5 54 12 12 = true := by
  decide +kernel

theorem s05 : StripPasses I mdl 5 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t05_00⟩, ⟨_, _, t05_01⟩, ⟨_, _, t05_02⟩, ⟨_, _, t05_03⟩, ⟨_, _, t05_04⟩, ⟨_, _, t05_05⟩, ⟨_, _, t05_06⟩, ⟨_, _, t05_07⟩, ⟨_, _, t05_08⟩, ⟨_, _, t05_09⟩, ⟨_, _, t05_10⟩, ⟨_, _, t05_11⟩, ⟨_, _, t05_12⟩, ⟨_, _, t05_13⟩, ⟨_, _, t05_14⟩, ⟨_, _, t05_15⟩, ⟨_, _, t05_16⟩, ⟨_, _, t05_17⟩, ⟨_, _, t05_18⟩, ⟨_, _, t05_19⟩, ⟨_, _, t05_20⟩, ⟨_, _, t05_21⟩, ⟨_, _, t05_22⟩, ⟨_, _, t05_23⟩, ⟨_, _, t05_24⟩, ⟨_, _, t05_25⟩, ⟨_, _, t05_26⟩, ⟨_, _, t05_27⟩, ⟨_, _, t05_28⟩, ⟨_, _, t05_29⟩, ⟨_, _, t05_30⟩, ⟨_, _, t05_31⟩, ⟨_, _, t05_32⟩, ⟨_, _, t05_33⟩, ⟨_, _, t05_34⟩, ⟨_, _, t05_35⟩, ⟨_, _, t05_36⟩, ⟨_, _, t05_37⟩, ⟨_, _, t05_38⟩, ⟨_, _, t05_39⟩, ⟨_, _, t05_40⟩, ⟨_, _, t05_41⟩, ⟨_, _, t05_42⟩, ⟨_, _, t05_43⟩, ⟨_, _, t05_44⟩, ⟨_, _, t05_45⟩, ⟨_, _, t05_46⟩, ⟨_, _, t05_47⟩, ⟨_, _, t05_48⟩, ⟨_, _, t05_49⟩, ⟨_, _, t05_50⟩, ⟨_, _, t05_51⟩, ⟨_, _, t05_52⟩, ⟨_, _, t05_53⟩, ⟨_, _, t05_54⟩])

end Erdos883.MidCerts.I33649
