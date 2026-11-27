import Erdos883.MidCerts.I16000

/-! Strip box `(19, 19, 19)` on `[16000, 25000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I16000

open Erdos883.Mid

theorem t19_00 : stripOne I mdl 19 0 12 12 = true := by
  decide +kernel

theorem t19_01 : stripOne I mdl 19 1 12 12 = true := by
  decide +kernel

theorem t19_02 : stripOne I mdl 19 2 12 12 = true := by
  decide +kernel

theorem t19_03 : stripOne I mdl 19 3 12 12 = true := by
  decide +kernel

theorem t19_04 : stripOne I mdl 19 4 12 12 = true := by
  decide +kernel

theorem t19_05 : stripOne I mdl 19 5 12 12 = true := by
  decide +kernel

theorem t19_06 : stripOne I mdl 19 6 12 12 = true := by
  decide +kernel

theorem t19_07 : stripOne I mdl 19 7 12 12 = true := by
  decide +kernel

theorem t19_08 : stripOne I mdl 19 8 12 12 = true := by
  decide +kernel

theorem t19_09 : stripOne I mdl 19 9 12 12 = true := by
  decide +kernel

theorem t19_10 : stripOne I mdl 19 10 12 12 = true := by
  decide +kernel

theorem t19_11 : stripOne I mdl 19 11 12 12 = true := by
  decide +kernel

theorem t19_12 : stripOne I mdl 19 12 12 12 = true := by
  decide +kernel

theorem t19_13 : stripOne I mdl 19 13 12 12 = true := by
  decide +kernel

theorem t19_14 : stripOne I mdl 19 14 12 12 = true := by
  decide +kernel

theorem t19_15 : stripOne I mdl 19 15 12 12 = true := by
  decide +kernel

theorem t19_16 : stripOne I mdl 19 16 12 12 = true := by
  decide +kernel

theorem t19_17 : stripOne I mdl 19 17 12 12 = true := by
  decide +kernel

theorem t19_18 : stripOne I mdl 19 18 12 12 = true := by
  decide +kernel

theorem t19_19 : stripOne I mdl 19 19 12 12 = true := by
  decide +kernel

theorem t19_20 : stripOne I mdl 19 20 12 12 = true := by
  decide +kernel

theorem t19_21 : stripOne I mdl 19 21 12 12 = true := by
  decide +kernel

theorem t19_22 : stripOne I mdl 19 22 12 12 = true := by
  decide +kernel

theorem t19_23 : stripOne I mdl 19 23 12 12 = true := by
  decide +kernel

theorem t19_24 : stripOne I mdl 19 24 12 12 = true := by
  decide +kernel

theorem t19_25 : stripOne I mdl 19 25 12 12 = true := by
  decide +kernel

theorem t19_26 : stripOne I mdl 19 26 12 12 = true := by
  decide +kernel

theorem t19_27 : stripOne I mdl 19 27 12 12 = true := by
  decide +kernel

theorem t19_28 : stripOne I mdl 19 28 12 12 = true := by
  decide +kernel

theorem t19_29 : stripOne I mdl 19 29 12 12 = true := by
  decide +kernel

theorem t19_30 : stripOne I mdl 19 30 12 12 = true := by
  decide +kernel

theorem t19_31 : stripOne I mdl 19 31 12 12 = true := by
  decide +kernel

theorem t19_32 : stripOne I mdl 19 32 12 12 = true := by
  decide +kernel

theorem t19_33 : stripOne I mdl 19 33 12 12 = true := by
  decide +kernel

theorem t19_34 : stripOne I mdl 19 34 12 12 = true := by
  decide +kernel

theorem t19_35 : stripOne I mdl 19 35 12 12 = true := by
  decide +kernel

theorem t19_36 : stripOne I mdl 19 36 12 12 = true := by
  decide +kernel

theorem t19_37 : stripOne I mdl 19 37 12 12 = true := by
  decide +kernel

theorem t19_38 : stripOne I mdl 19 38 12 12 = true := by
  decide +kernel

theorem t19_39 : stripOne I mdl 19 39 12 12 = true := by
  decide +kernel

theorem t19_40 : stripOne I mdl 19 40 12 12 = true := by
  decide +kernel

theorem t19_41 : stripOne I mdl 19 41 12 12 = true := by
  decide +kernel

theorem t19_42 : stripOne I mdl 19 42 12 12 = true := by
  decide +kernel

theorem t19_43 : stripOne I mdl 19 43 12 12 = true := by
  decide +kernel

theorem t19_44 : stripOne I mdl 19 44 12 12 = true := by
  decide +kernel

theorem t19_45 : stripOne I mdl 19 45 12 12 = true := by
  decide +kernel

theorem t19_46 : stripOne I mdl 19 46 12 12 = true := by
  decide +kernel

theorem t19_47 : stripOne I mdl 19 47 12 12 = true := by
  decide +kernel

theorem t19_48 : stripOne I mdl 19 48 12 12 = true := by
  decide +kernel

theorem t19_49 : stripOne I mdl 19 49 12 12 = true := by
  decide +kernel

theorem t19_50 : stripOne I mdl 19 50 12 12 = true := by
  decide +kernel

theorem t19_51 : stripOne I mdl 19 51 12 12 = true := by
  decide +kernel

theorem t19_52 : stripOne I mdl 19 52 12 12 = true := by
  decide +kernel

theorem t19_53 : stripOne I mdl 19 53 12 12 = true := by
  decide +kernel

theorem t19_54 : stripOne I mdl 19 54 12 11 = true := by
  decide +kernel

theorem s19 : StripPasses I mdl 19 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t19_00⟩, ⟨_, _, t19_01⟩, ⟨_, _, t19_02⟩, ⟨_, _, t19_03⟩, ⟨_, _, t19_04⟩, ⟨_, _, t19_05⟩, ⟨_, _, t19_06⟩, ⟨_, _, t19_07⟩, ⟨_, _, t19_08⟩, ⟨_, _, t19_09⟩, ⟨_, _, t19_10⟩, ⟨_, _, t19_11⟩, ⟨_, _, t19_12⟩, ⟨_, _, t19_13⟩, ⟨_, _, t19_14⟩, ⟨_, _, t19_15⟩, ⟨_, _, t19_16⟩, ⟨_, _, t19_17⟩, ⟨_, _, t19_18⟩, ⟨_, _, t19_19⟩, ⟨_, _, t19_20⟩, ⟨_, _, t19_21⟩, ⟨_, _, t19_22⟩, ⟨_, _, t19_23⟩, ⟨_, _, t19_24⟩, ⟨_, _, t19_25⟩, ⟨_, _, t19_26⟩, ⟨_, _, t19_27⟩, ⟨_, _, t19_28⟩, ⟨_, _, t19_29⟩, ⟨_, _, t19_30⟩, ⟨_, _, t19_31⟩, ⟨_, _, t19_32⟩, ⟨_, _, t19_33⟩, ⟨_, _, t19_34⟩, ⟨_, _, t19_35⟩, ⟨_, _, t19_36⟩, ⟨_, _, t19_37⟩, ⟨_, _, t19_38⟩, ⟨_, _, t19_39⟩, ⟨_, _, t19_40⟩, ⟨_, _, t19_41⟩, ⟨_, _, t19_42⟩, ⟨_, _, t19_43⟩, ⟨_, _, t19_44⟩, ⟨_, _, t19_45⟩, ⟨_, _, t19_46⟩, ⟨_, _, t19_47⟩, ⟨_, _, t19_48⟩, ⟨_, _, t19_49⟩, ⟨_, _, t19_50⟩, ⟨_, _, t19_51⟩, ⟨_, _, t19_52⟩, ⟨_, _, t19_53⟩, ⟨_, _, t19_54⟩])

end Erdos883.MidCerts.I16000
