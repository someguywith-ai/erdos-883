import Erdos883.Main
import Erdos883.CnPMain
import Erdos883.CnMainX
import Erdos883.CnCheck4Main

/-! Axiom check for the headline theorems of `Erdos883/Main.lean`.
Expected output for each: `[propext, Classical.choice, Quot.sound]`
(no `sorryAx`, no `Lean.ofReduceBool`). -/

#print axioms Erdos883.erdos883_upTo_600
#print axioms Erdos883.erdos883_upTo_1700
#print axioms Erdos883.erdos883_upTo_4800
#print axioms Erdos883.erdos883_triangle
#print axioms Erdos883.erdos883_upTo_84_independent
#print axioms Erdos883.erdos883_of_supplies
#print axioms Erdos883.erdos883_proved
#print axioms Erdos883.Assembly.lemmaGStatement_holds
#print axioms Erdos883.lemmaG
#print axioms Erdos883.shift_lemma
#print axioms Erdos883.Dom.goodList_iff_good
#print axioms Erdos883.Dom.lemmaD_IL
#print axioms Erdos883.Sieve.omega5_le_W_140316
#print axioms Erdos883.Sieve.LEv_lower
#print axioms Erdos883.CnP.mainConjectureUpTo_P800
#print axioms Erdos883.Cn.mainConjectureUpTo_4800
#print axioms Erdos883.CnP4.mainConjectureUpTo_Q1750
