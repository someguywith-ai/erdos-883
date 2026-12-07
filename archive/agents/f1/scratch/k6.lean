import Erdos883.MidFast
open Erdos883.Mid Erdos883.Asym.Box
set_option maxRecDepth 100000
def toyQ (s : ℚ) : ℚ := max (1/2) (min 1 (1/2 + s / 4))
def toyF (y : ℚ) : ℚ := if y ≤ 1/2 then 0 else min 2 (4 * (y - 1/2))
def toy : Model := ⟨toyQ, toyQ, toyF, fun y => toyF y / 2⟩
def I0 : Iv := ⟨4801, 6544, 64, 4⟩
#eval [50,100,200].map fun M => (buildExplicit ⟨toy, I0.u1, M, I0.THR⟩ (boxBp I0 18 2 19) Kind.TU 3 false).map (fun b => (fastSlackI I0 b, slackI I0 b))
theorem t50 : (match buildExplicit ⟨toy, I0.u1, 50, I0.THR⟩ (boxBp I0 18 2 19) Kind.TU 3 false with
   | some b => decide (-1000 ≤ fastSlackI I0 b) | none => false) = true := by decide +kernel
