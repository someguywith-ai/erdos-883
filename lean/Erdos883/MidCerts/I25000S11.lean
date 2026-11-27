import Erdos883.MidCerts.I25000

/-! Strip box `(11, 11, 19)` on `[25000, 33648]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I25000

open Erdos883.Mid

theorem t11_00 : stripOne I mdl 11 0 12 12 = true := by
  decide +kernel

theorem t11_01 : stripOne I mdl 11 1 12 12 = true := by
  decide +kernel

theorem t11_02 : stripOne I mdl 11 2 12 12 = true := by
  decide +kernel

theorem t11_03 : stripOne I mdl 11 3 12 12 = true := by
  decide +kernel

theorem t11_04 : stripOne I mdl 11 4 12 12 = true := by
  decide +kernel

theorem t11_05 : stripOne I mdl 11 5 12 12 = true := by
  decide +kernel

theorem t11_06 : stripOne I mdl 11 6 12 12 = true := by
  decide +kernel

theorem t11_07 : stripOne I mdl 11 7 12 12 = true := by
  decide +kernel

theorem t11_08 : stripOne I mdl 11 8 12 12 = true := by
  decide +kernel

theorem t11_09 : stripOne I mdl 11 9 12 12 = true := by
  decide +kernel

theorem t11_10 : stripOne I mdl 11 10 12 12 = true := by
  decide +kernel

theorem t11_11 : stripOne I mdl 11 11 12 12 = true := by
  decide +kernel

theorem t11_12 : stripOne I mdl 11 12 12 12 = true := by
  decide +kernel

theorem t11_13 : stripOne I mdl 11 13 12 12 = true := by
  decide +kernel

theorem t11_14 : stripOne I mdl 11 14 12 12 = true := by
  decide +kernel

theorem t11_15 : stripOne I mdl 11 15 12 12 = true := by
  decide +kernel

theorem t11_16 : stripOne I mdl 11 16 12 12 = true := by
  decide +kernel

theorem t11_17 : stripOne I mdl 11 17 12 12 = true := by
  decide +kernel

theorem t11_18 : stripOne I mdl 11 18 12 12 = true := by
  decide +kernel

theorem t11_19 : stripOne I mdl 11 19 12 12 = true := by
  decide +kernel

theorem t11_20 : stripOne I mdl 11 20 12 12 = true := by
  decide +kernel

theorem t11_21 : stripOne I mdl 11 21 12 12 = true := by
  decide +kernel

theorem t11_22 : stripOne I mdl 11 22 12 12 = true := by
  decide +kernel

theorem t11_23 : stripOne I mdl 11 23 12 12 = true := by
  decide +kernel

theorem t11_24 : stripOne I mdl 11 24 12 12 = true := by
  decide +kernel

theorem t11_25 : stripOne I mdl 11 25 12 12 = true := by
  decide +kernel

theorem t11_26 : stripOne I mdl 11 26 12 12 = true := by
  decide +kernel

theorem t11_27 : stripOne I mdl 11 27 12 12 = true := by
  decide +kernel

theorem t11_28 : stripOne I mdl 11 28 12 12 = true := by
  decide +kernel

theorem t11_29 : stripOne I mdl 11 29 12 12 = true := by
  decide +kernel

theorem t11_30 : stripOne I mdl 11 30 12 12 = true := by
  decide +kernel

theorem t11_31 : stripOne I mdl 11 31 12 12 = true := by
  decide +kernel

theorem t11_32 : stripOne I mdl 11 32 12 12 = true := by
  decide +kernel

theorem t11_33 : stripOne I mdl 11 33 12 12 = true := by
  decide +kernel

theorem t11_34 : stripOne I mdl 11 34 12 12 = true := by
  decide +kernel

theorem t11_35 : stripOne I mdl 11 35 12 12 = true := by
  decide +kernel

theorem t11_36 : stripOne I mdl 11 36 12 12 = true := by
  decide +kernel

theorem t11_37 : stripOne I mdl 11 37 12 12 = true := by
  decide +kernel

theorem t11_38 : stripOne I mdl 11 38 12 12 = true := by
  decide +kernel

theorem t11_39 : stripOne I mdl 11 39 12 12 = true := by
  decide +kernel

theorem t11_40 : stripOne I mdl 11 40 12 12 = true := by
  decide +kernel

theorem t11_41 : stripOne I mdl 11 41 12 12 = true := by
  decide +kernel

theorem t11_42 : stripOne I mdl 11 42 12 12 = true := by
  decide +kernel

theorem t11_43 : stripOne I mdl 11 43 12 12 = true := by
  decide +kernel

theorem t11_44 : stripOne I mdl 11 44 12 12 = true := by
  decide +kernel

theorem t11_45 : stripOne I mdl 11 45 12 12 = true := by
  decide +kernel

theorem t11_46 : stripOne I mdl 11 46 12 12 = true := by
  decide +kernel

theorem t11_47 : stripOne I mdl 11 47 12 12 = true := by
  decide +kernel

theorem t11_48 : stripOne I mdl 11 48 12 12 = true := by
  decide +kernel

theorem t11_49 : stripOne I mdl 11 49 12 12 = true := by
  decide +kernel

theorem t11_50 : stripOne I mdl 11 50 12 12 = true := by
  decide +kernel

theorem t11_51 : stripOne I mdl 11 51 12 12 = true := by
  decide +kernel

theorem t11_52 : stripOne I mdl 11 52 12 12 = true := by
  decide +kernel

theorem t11_53 : stripOne I mdl 11 53 12 12 = true := by
  decide +kernel

theorem t11_54 : stripOne I mdl 11 54 12 12 = true := by
  decide +kernel

theorem s11 : StripPasses I mdl 11 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t11_00⟩, ⟨_, _, t11_01⟩, ⟨_, _, t11_02⟩, ⟨_, _, t11_03⟩, ⟨_, _, t11_04⟩, ⟨_, _, t11_05⟩, ⟨_, _, t11_06⟩, ⟨_, _, t11_07⟩, ⟨_, _, t11_08⟩, ⟨_, _, t11_09⟩, ⟨_, _, t11_10⟩, ⟨_, _, t11_11⟩, ⟨_, _, t11_12⟩, ⟨_, _, t11_13⟩, ⟨_, _, t11_14⟩, ⟨_, _, t11_15⟩, ⟨_, _, t11_16⟩, ⟨_, _, t11_17⟩, ⟨_, _, t11_18⟩, ⟨_, _, t11_19⟩, ⟨_, _, t11_20⟩, ⟨_, _, t11_21⟩, ⟨_, _, t11_22⟩, ⟨_, _, t11_23⟩, ⟨_, _, t11_24⟩, ⟨_, _, t11_25⟩, ⟨_, _, t11_26⟩, ⟨_, _, t11_27⟩, ⟨_, _, t11_28⟩, ⟨_, _, t11_29⟩, ⟨_, _, t11_30⟩, ⟨_, _, t11_31⟩, ⟨_, _, t11_32⟩, ⟨_, _, t11_33⟩, ⟨_, _, t11_34⟩, ⟨_, _, t11_35⟩, ⟨_, _, t11_36⟩, ⟨_, _, t11_37⟩, ⟨_, _, t11_38⟩, ⟨_, _, t11_39⟩, ⟨_, _, t11_40⟩, ⟨_, _, t11_41⟩, ⟨_, _, t11_42⟩, ⟨_, _, t11_43⟩, ⟨_, _, t11_44⟩, ⟨_, _, t11_45⟩, ⟨_, _, t11_46⟩, ⟨_, _, t11_47⟩, ⟨_, _, t11_48⟩, ⟨_, _, t11_49⟩, ⟨_, _, t11_50⟩, ⟨_, _, t11_51⟩, ⟨_, _, t11_52⟩, ⟨_, _, t11_53⟩, ⟨_, _, t11_54⟩])

end Erdos883.MidCerts.I25000
