import Erdos883.MidCerts.I33649

/-! Strip box `(15, 15, 19)` on `[33649, 50000]` (F1): one kernel check per sub-box, cell numbers
`(Mb, Mt)` from agents/f1/stripM.py. -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Erdos883.MidCerts.I33649

open Erdos883.Mid

theorem t15_00 : stripOne I mdl 15 0 12 12 = true := by
  decide +kernel

theorem t15_01 : stripOne I mdl 15 1 12 12 = true := by
  decide +kernel

theorem t15_02 : stripOne I mdl 15 2 12 12 = true := by
  decide +kernel

theorem t15_03 : stripOne I mdl 15 3 12 12 = true := by
  decide +kernel

theorem t15_04 : stripOne I mdl 15 4 12 12 = true := by
  decide +kernel

theorem t15_05 : stripOne I mdl 15 5 12 12 = true := by
  decide +kernel

theorem t15_06 : stripOne I mdl 15 6 12 12 = true := by
  decide +kernel

theorem t15_07 : stripOne I mdl 15 7 12 12 = true := by
  decide +kernel

theorem t15_08 : stripOne I mdl 15 8 12 12 = true := by
  decide +kernel

theorem t15_09 : stripOne I mdl 15 9 12 12 = true := by
  decide +kernel

theorem t15_10 : stripOne I mdl 15 10 12 12 = true := by
  decide +kernel

theorem t15_11 : stripOne I mdl 15 11 12 12 = true := by
  decide +kernel

theorem t15_12 : stripOne I mdl 15 12 12 12 = true := by
  decide +kernel

theorem t15_13 : stripOne I mdl 15 13 12 12 = true := by
  decide +kernel

theorem t15_14 : stripOne I mdl 15 14 12 12 = true := by
  decide +kernel

theorem t15_15 : stripOne I mdl 15 15 12 12 = true := by
  decide +kernel

theorem t15_16 : stripOne I mdl 15 16 12 12 = true := by
  decide +kernel

theorem t15_17 : stripOne I mdl 15 17 12 12 = true := by
  decide +kernel

theorem t15_18 : stripOne I mdl 15 18 12 12 = true := by
  decide +kernel

theorem t15_19 : stripOne I mdl 15 19 12 12 = true := by
  decide +kernel

theorem t15_20 : stripOne I mdl 15 20 12 12 = true := by
  decide +kernel

theorem t15_21 : stripOne I mdl 15 21 12 12 = true := by
  decide +kernel

theorem t15_22 : stripOne I mdl 15 22 12 12 = true := by
  decide +kernel

theorem t15_23 : stripOne I mdl 15 23 12 12 = true := by
  decide +kernel

theorem t15_24 : stripOne I mdl 15 24 12 12 = true := by
  decide +kernel

theorem t15_25 : stripOne I mdl 15 25 12 12 = true := by
  decide +kernel

theorem t15_26 : stripOne I mdl 15 26 12 12 = true := by
  decide +kernel

theorem t15_27 : stripOne I mdl 15 27 12 12 = true := by
  decide +kernel

theorem t15_28 : stripOne I mdl 15 28 12 12 = true := by
  decide +kernel

theorem t15_29 : stripOne I mdl 15 29 12 12 = true := by
  decide +kernel

theorem t15_30 : stripOne I mdl 15 30 12 12 = true := by
  decide +kernel

theorem t15_31 : stripOne I mdl 15 31 12 12 = true := by
  decide +kernel

theorem t15_32 : stripOne I mdl 15 32 12 12 = true := by
  decide +kernel

theorem t15_33 : stripOne I mdl 15 33 12 12 = true := by
  decide +kernel

theorem t15_34 : stripOne I mdl 15 34 12 12 = true := by
  decide +kernel

theorem t15_35 : stripOne I mdl 15 35 12 12 = true := by
  decide +kernel

theorem t15_36 : stripOne I mdl 15 36 12 12 = true := by
  decide +kernel

theorem t15_37 : stripOne I mdl 15 37 12 12 = true := by
  decide +kernel

theorem t15_38 : stripOne I mdl 15 38 12 12 = true := by
  decide +kernel

theorem t15_39 : stripOne I mdl 15 39 12 12 = true := by
  decide +kernel

theorem t15_40 : stripOne I mdl 15 40 12 12 = true := by
  decide +kernel

theorem t15_41 : stripOne I mdl 15 41 12 12 = true := by
  decide +kernel

theorem t15_42 : stripOne I mdl 15 42 12 12 = true := by
  decide +kernel

theorem t15_43 : stripOne I mdl 15 43 12 12 = true := by
  decide +kernel

theorem t15_44 : stripOne I mdl 15 44 12 12 = true := by
  decide +kernel

theorem t15_45 : stripOne I mdl 15 45 12 12 = true := by
  decide +kernel

theorem t15_46 : stripOne I mdl 15 46 12 12 = true := by
  decide +kernel

theorem t15_47 : stripOne I mdl 15 47 12 12 = true := by
  decide +kernel

theorem t15_48 : stripOne I mdl 15 48 12 12 = true := by
  decide +kernel

theorem t15_49 : stripOne I mdl 15 49 12 12 = true := by
  decide +kernel

theorem t15_50 : stripOne I mdl 15 50 12 12 = true := by
  decide +kernel

theorem t15_51 : stripOne I mdl 15 51 12 12 = true := by
  decide +kernel

theorem t15_52 : stripOne I mdl 15 52 12 12 = true := by
  decide +kernel

theorem t15_53 : stripOne I mdl 15 53 12 12 = true := by
  decide +kernel

theorem t15_54 : stripOne I mdl 15 54 12 12 = true := by
  decide +kernel

theorem s15 : StripPasses I mdl 15 :=
  strip_of_all (L := 55) (by decide +kernel) (fun i hi => by
    interval_cases i
    exacts [⟨_, _, t15_00⟩, ⟨_, _, t15_01⟩, ⟨_, _, t15_02⟩, ⟨_, _, t15_03⟩, ⟨_, _, t15_04⟩, ⟨_, _, t15_05⟩, ⟨_, _, t15_06⟩, ⟨_, _, t15_07⟩, ⟨_, _, t15_08⟩, ⟨_, _, t15_09⟩, ⟨_, _, t15_10⟩, ⟨_, _, t15_11⟩, ⟨_, _, t15_12⟩, ⟨_, _, t15_13⟩, ⟨_, _, t15_14⟩, ⟨_, _, t15_15⟩, ⟨_, _, t15_16⟩, ⟨_, _, t15_17⟩, ⟨_, _, t15_18⟩, ⟨_, _, t15_19⟩, ⟨_, _, t15_20⟩, ⟨_, _, t15_21⟩, ⟨_, _, t15_22⟩, ⟨_, _, t15_23⟩, ⟨_, _, t15_24⟩, ⟨_, _, t15_25⟩, ⟨_, _, t15_26⟩, ⟨_, _, t15_27⟩, ⟨_, _, t15_28⟩, ⟨_, _, t15_29⟩, ⟨_, _, t15_30⟩, ⟨_, _, t15_31⟩, ⟨_, _, t15_32⟩, ⟨_, _, t15_33⟩, ⟨_, _, t15_34⟩, ⟨_, _, t15_35⟩, ⟨_, _, t15_36⟩, ⟨_, _, t15_37⟩, ⟨_, _, t15_38⟩, ⟨_, _, t15_39⟩, ⟨_, _, t15_40⟩, ⟨_, _, t15_41⟩, ⟨_, _, t15_42⟩, ⟨_, _, t15_43⟩, ⟨_, _, t15_44⟩, ⟨_, _, t15_45⟩, ⟨_, _, t15_46⟩, ⟨_, _, t15_47⟩, ⟨_, _, t15_48⟩, ⟨_, _, t15_49⟩, ⟨_, _, t15_50⟩, ⟨_, _, t15_51⟩, ⟨_, _, t15_52⟩, ⟨_, _, t15_53⟩, ⟨_, _, t15_54⟩])

end Erdos883.MidCerts.I33649
