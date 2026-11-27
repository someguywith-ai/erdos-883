import Erdos883.MidCerts.I10000

/-! Strip box `(2, 2, 19)` on `[10000, 16000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I10000

open Erdos883.Mid

theorem t02_00 : stripOne I mdl 2 0 12 12 = true := by
  decide +kernel

theorem t02_01 : stripOne I mdl 2 1 12 12 = true := by
  decide +kernel

theorem t02_02 : stripOne I mdl 2 2 12 12 = true := by
  decide +kernel

theorem t02_03 : stripOne I mdl 2 3 12 12 = true := by
  decide +kernel

theorem t02_04 : stripOne I mdl 2 4 12 12 = true := by
  decide +kernel

theorem t02_05 : stripOne I mdl 2 5 12 12 = true := by
  decide +kernel

theorem t02_06 : stripOne I mdl 2 6 12 12 = true := by
  decide +kernel

theorem t02_07 : stripOne I mdl 2 7 12 12 = true := by
  decide +kernel

theorem t02_08 : stripOne I mdl 2 8 12 12 = true := by
  decide +kernel

theorem t02_09 : stripOne I mdl 2 9 12 12 = true := by
  decide +kernel

theorem t02_10 : stripOne I mdl 2 10 12 12 = true := by
  decide +kernel

theorem t02_11 : stripOne I mdl 2 11 12 12 = true := by
  decide +kernel

theorem t02_12 : stripOne I mdl 2 12 12 12 = true := by
  decide +kernel

theorem t02_13 : stripOne I mdl 2 13 12 12 = true := by
  decide +kernel

theorem t02_14 : stripOne I mdl 2 14 12 12 = true := by
  decide +kernel

theorem t02_15 : stripOne I mdl 2 15 12 12 = true := by
  decide +kernel

theorem t02_16 : stripOne I mdl 2 16 12 12 = true := by
  decide +kernel

theorem t02_17 : stripOne I mdl 2 17 12 12 = true := by
  decide +kernel

theorem t02_18 : stripOne I mdl 2 18 12 12 = true := by
  decide +kernel

theorem t02_19 : stripOne I mdl 2 19 12 12 = true := by
  decide +kernel

theorem t02_20 : stripOne I mdl 2 20 12 12 = true := by
  decide +kernel

theorem t02_21 : stripOne I mdl 2 21 12 12 = true := by
  decide +kernel

theorem t02_22 : stripOne I mdl 2 22 12 12 = true := by
  decide +kernel

theorem t02_23 : stripOne I mdl 2 23 12 12 = true := by
  decide +kernel

theorem t02_24 : stripOne I mdl 2 24 12 12 = true := by
  decide +kernel

theorem t02_25 : stripOne I mdl 2 25 12 12 = true := by
  decide +kernel

theorem t02_26 : stripOne I mdl 2 26 12 12 = true := by
  decide +kernel

theorem t02_27 : stripOne I mdl 2 27 12 12 = true := by
  decide +kernel

theorem t02_28 : stripOne I mdl 2 28 12 12 = true := by
  decide +kernel

theorem t02_29 : stripOne I mdl 2 29 12 12 = true := by
  decide +kernel

theorem t02_30 : stripOne I mdl 2 30 12 12 = true := by
  decide +kernel

theorem t02_31 : stripOne I mdl 2 31 12 12 = true := by
  decide +kernel

theorem t02_32 : stripOne I mdl 2 32 12 12 = true := by
  decide +kernel

theorem t02_33 : stripOne I mdl 2 33 12 12 = true := by
  decide +kernel

theorem t02_34 : stripOne I mdl 2 34 12 12 = true := by
  decide +kernel

theorem t02_35 : stripOne I mdl 2 35 12 12 = true := by
  decide +kernel

theorem t02_36 : stripOne I mdl 2 36 12 12 = true := by
  decide +kernel

theorem t02_37 : stripOne I mdl 2 37 12 12 = true := by
  decide +kernel

theorem t02_38 : stripOne I mdl 2 38 12 12 = true := by
  decide +kernel

theorem t02_39 : stripOne I mdl 2 39 12 12 = true := by
  decide +kernel

theorem t02_40 : stripOne I mdl 2 40 12 12 = true := by
  decide +kernel

theorem t02_41 : stripOne I mdl 2 41 12 12 = true := by
  decide +kernel

theorem t02_42 : stripOne I mdl 2 42 12 12 = true := by
  decide +kernel

theorem t02_43 : stripOne I mdl 2 43 12 12 = true := by
  decide +kernel

theorem t02_44 : stripOne I mdl 2 44 12 12 = true := by
  decide +kernel

theorem t02_45 : stripOne I mdl 2 45 12 12 = true := by
  decide +kernel

theorem t02_46 : stripOne I mdl 2 46 12 12 = true := by
  decide +kernel

theorem t02_47 : stripOne I mdl 2 47 12 12 = true := by
  decide +kernel

theorem t02_48 : stripOne I mdl 2 48 12 12 = true := by
  decide +kernel

theorem t02_49 : stripOne I mdl 2 49 12 12 = true := by
  decide +kernel

theorem t02_50 : stripOne I mdl 2 50 12 12 = true := by
  decide +kernel

theorem t02_51 : stripOne I mdl 2 51 12 12 = true := by
  decide +kernel

theorem t02_52 : stripOne I mdl 2 52 12 12 = true := by
  decide +kernel

theorem t02_53 : stripOne I mdl 2 53 12 12 = true := by
  decide +kernel

theorem t02_54 : stripOne I mdl 2 54 12 12 = true := by
  decide +kernel

theorem s02 : StripPasses I mdl 2 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t02_00⟩, ⟨_, _, t02_01⟩, ⟨_, _, t02_02⟩, ⟨_, _, t02_03⟩, ⟨_, _, t02_04⟩, ⟨_, _, t02_05⟩, ⟨_, _, t02_06⟩, ⟨_, _, t02_07⟩, ⟨_, _, t02_08⟩, ⟨_, _, t02_09⟩, ⟨_, _, t02_10⟩, ⟨_, _, t02_11⟩, ⟨_, _, t02_12⟩, ⟨_, _, t02_13⟩, ⟨_, _, t02_14⟩, ⟨_, _, t02_15⟩, ⟨_, _, t02_16⟩, ⟨_, _, t02_17⟩, ⟨_, _, t02_18⟩, ⟨_, _, t02_19⟩, ⟨_, _, t02_20⟩, ⟨_, _, t02_21⟩, ⟨_, _, t02_22⟩, ⟨_, _, t02_23⟩, ⟨_, _, t02_24⟩, ⟨_, _, t02_25⟩, ⟨_, _, t02_26⟩, ⟨_, _, t02_27⟩, ⟨_, _, t02_28⟩, ⟨_, _, t02_29⟩, ⟨_, _, t02_30⟩, ⟨_, _, t02_31⟩, ⟨_, _, t02_32⟩, ⟨_, _, t02_33⟩, ⟨_, _, t02_34⟩, ⟨_, _, t02_35⟩, ⟨_, _, t02_36⟩, ⟨_, _, t02_37⟩, ⟨_, _, t02_38⟩, ⟨_, _, t02_39⟩, ⟨_, _, t02_40⟩, ⟨_, _, t02_41⟩, ⟨_, _, t02_42⟩, ⟨_, _, t02_43⟩, ⟨_, _, t02_44⟩, ⟨_, _, t02_45⟩, ⟨_, _, t02_46⟩, ⟨_, _, t02_47⟩, ⟨_, _, t02_48⟩, ⟨_, _, t02_49⟩, ⟨_, _, t02_50⟩, ⟨_, _, t02_51⟩, ⟨_, _, t02_52⟩, ⟨_, _, t02_53⟩, ⟨_, _, t02_54⟩])

end Erdos883.MidCerts.I10000
