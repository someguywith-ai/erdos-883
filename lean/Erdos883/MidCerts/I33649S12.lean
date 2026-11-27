import Erdos883.MidCerts.I33649

/-! Strip box `(12, 12, 19)` on `[33649, 50000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid

theorem t12_00 : stripOne I mdl 12 0 12 12 = true := by
  decide +kernel

theorem t12_01 : stripOne I mdl 12 1 12 12 = true := by
  decide +kernel

theorem t12_02 : stripOne I mdl 12 2 12 12 = true := by
  decide +kernel

theorem t12_03 : stripOne I mdl 12 3 12 12 = true := by
  decide +kernel

theorem t12_04 : stripOne I mdl 12 4 12 12 = true := by
  decide +kernel

theorem t12_05 : stripOne I mdl 12 5 12 12 = true := by
  decide +kernel

theorem t12_06 : stripOne I mdl 12 6 12 12 = true := by
  decide +kernel

theorem t12_07 : stripOne I mdl 12 7 12 12 = true := by
  decide +kernel

theorem t12_08 : stripOne I mdl 12 8 12 12 = true := by
  decide +kernel

theorem t12_09 : stripOne I mdl 12 9 12 12 = true := by
  decide +kernel

theorem t12_10 : stripOne I mdl 12 10 12 12 = true := by
  decide +kernel

theorem t12_11 : stripOne I mdl 12 11 12 12 = true := by
  decide +kernel

theorem t12_12 : stripOne I mdl 12 12 12 12 = true := by
  decide +kernel

theorem t12_13 : stripOne I mdl 12 13 12 12 = true := by
  decide +kernel

theorem t12_14 : stripOne I mdl 12 14 12 12 = true := by
  decide +kernel

theorem t12_15 : stripOne I mdl 12 15 12 12 = true := by
  decide +kernel

theorem t12_16 : stripOne I mdl 12 16 12 12 = true := by
  decide +kernel

theorem t12_17 : stripOne I mdl 12 17 12 12 = true := by
  decide +kernel

theorem t12_18 : stripOne I mdl 12 18 12 12 = true := by
  decide +kernel

theorem t12_19 : stripOne I mdl 12 19 12 12 = true := by
  decide +kernel

theorem t12_20 : stripOne I mdl 12 20 12 12 = true := by
  decide +kernel

theorem t12_21 : stripOne I mdl 12 21 12 12 = true := by
  decide +kernel

theorem t12_22 : stripOne I mdl 12 22 12 12 = true := by
  decide +kernel

theorem t12_23 : stripOne I mdl 12 23 12 12 = true := by
  decide +kernel

theorem t12_24 : stripOne I mdl 12 24 12 12 = true := by
  decide +kernel

theorem t12_25 : stripOne I mdl 12 25 12 12 = true := by
  decide +kernel

theorem t12_26 : stripOne I mdl 12 26 12 12 = true := by
  decide +kernel

theorem t12_27 : stripOne I mdl 12 27 12 12 = true := by
  decide +kernel

theorem t12_28 : stripOne I mdl 12 28 12 12 = true := by
  decide +kernel

theorem t12_29 : stripOne I mdl 12 29 12 12 = true := by
  decide +kernel

theorem t12_30 : stripOne I mdl 12 30 12 12 = true := by
  decide +kernel

theorem t12_31 : stripOne I mdl 12 31 12 12 = true := by
  decide +kernel

theorem t12_32 : stripOne I mdl 12 32 12 12 = true := by
  decide +kernel

theorem t12_33 : stripOne I mdl 12 33 12 12 = true := by
  decide +kernel

theorem t12_34 : stripOne I mdl 12 34 12 12 = true := by
  decide +kernel

theorem t12_35 : stripOne I mdl 12 35 12 12 = true := by
  decide +kernel

theorem t12_36 : stripOne I mdl 12 36 12 12 = true := by
  decide +kernel

theorem t12_37 : stripOne I mdl 12 37 12 12 = true := by
  decide +kernel

theorem t12_38 : stripOne I mdl 12 38 12 12 = true := by
  decide +kernel

theorem t12_39 : stripOne I mdl 12 39 12 12 = true := by
  decide +kernel

theorem t12_40 : stripOne I mdl 12 40 12 12 = true := by
  decide +kernel

theorem t12_41 : stripOne I mdl 12 41 12 12 = true := by
  decide +kernel

theorem t12_42 : stripOne I mdl 12 42 12 12 = true := by
  decide +kernel

theorem t12_43 : stripOne I mdl 12 43 12 12 = true := by
  decide +kernel

theorem t12_44 : stripOne I mdl 12 44 12 12 = true := by
  decide +kernel

theorem t12_45 : stripOne I mdl 12 45 12 12 = true := by
  decide +kernel

theorem t12_46 : stripOne I mdl 12 46 12 12 = true := by
  decide +kernel

theorem t12_47 : stripOne I mdl 12 47 12 12 = true := by
  decide +kernel

theorem t12_48 : stripOne I mdl 12 48 12 12 = true := by
  decide +kernel

theorem t12_49 : stripOne I mdl 12 49 12 12 = true := by
  decide +kernel

theorem t12_50 : stripOne I mdl 12 50 12 12 = true := by
  decide +kernel

theorem t12_51 : stripOne I mdl 12 51 12 12 = true := by
  decide +kernel

theorem t12_52 : stripOne I mdl 12 52 12 12 = true := by
  decide +kernel

theorem t12_53 : stripOne I mdl 12 53 12 12 = true := by
  decide +kernel

theorem t12_54 : stripOne I mdl 12 54 12 12 = true := by
  decide +kernel

theorem s12 : StripPasses I mdl 12 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t12_00⟩, ⟨_, _, t12_01⟩, ⟨_, _, t12_02⟩, ⟨_, _, t12_03⟩, ⟨_, _, t12_04⟩, ⟨_, _, t12_05⟩, ⟨_, _, t12_06⟩, ⟨_, _, t12_07⟩, ⟨_, _, t12_08⟩, ⟨_, _, t12_09⟩, ⟨_, _, t12_10⟩, ⟨_, _, t12_11⟩, ⟨_, _, t12_12⟩, ⟨_, _, t12_13⟩, ⟨_, _, t12_14⟩, ⟨_, _, t12_15⟩, ⟨_, _, t12_16⟩, ⟨_, _, t12_17⟩, ⟨_, _, t12_18⟩, ⟨_, _, t12_19⟩, ⟨_, _, t12_20⟩, ⟨_, _, t12_21⟩, ⟨_, _, t12_22⟩, ⟨_, _, t12_23⟩, ⟨_, _, t12_24⟩, ⟨_, _, t12_25⟩, ⟨_, _, t12_26⟩, ⟨_, _, t12_27⟩, ⟨_, _, t12_28⟩, ⟨_, _, t12_29⟩, ⟨_, _, t12_30⟩, ⟨_, _, t12_31⟩, ⟨_, _, t12_32⟩, ⟨_, _, t12_33⟩, ⟨_, _, t12_34⟩, ⟨_, _, t12_35⟩, ⟨_, _, t12_36⟩, ⟨_, _, t12_37⟩, ⟨_, _, t12_38⟩, ⟨_, _, t12_39⟩, ⟨_, _, t12_40⟩, ⟨_, _, t12_41⟩, ⟨_, _, t12_42⟩, ⟨_, _, t12_43⟩, ⟨_, _, t12_44⟩, ⟨_, _, t12_45⟩, ⟨_, _, t12_46⟩, ⟨_, _, t12_47⟩, ⟨_, _, t12_48⟩, ⟨_, _, t12_49⟩, ⟨_, _, t12_50⟩, ⟨_, _, t12_51⟩, ⟨_, _, t12_52⟩, ⟨_, _, t12_53⟩, ⟨_, _, t12_54⟩])

end Erdos883.MidCerts.I33649
