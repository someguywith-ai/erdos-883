import Erdos883.MidBox
open Erdos883.Mid Erdos883.Asym.Box
set_option maxRecDepth 100000
def toyQ (s : ℚ) : ℚ := max (1/2) (min 1 (1/2 + s / 4))
def toyF (y : ℚ) : ℚ := if y ≤ 1/2 then 0 else min 2 (4 * (y - 1/2))
def toy : Model := ⟨toyQ, toyQ, toyF, fun y => toyF y / 2⟩
def I0 : Iv := ⟨4801, 6544, 64, 4⟩
#eval (buildExplicit ⟨toy, I0.u1, 12, I0.THR⟩ (boxBp I0 1 0 0) Kind.TU 5 false).map (fun b => (b.items.length, slackPv K0 b I0.u1 I0.e * I0.q1))
#eval (buildExplicit ⟨toy, I0.u1, 50, I0.THR⟩ (boxBp I0 1 0 0) Kind.TU 5 false).map (fun b => (b.items.length, slackPv K0 b I0.u1 I0.e * I0.q1))
theorem t12 : (match buildExplicit ⟨toy, I0.u1, 12, I0.THR⟩ (boxBp I0 1 0 0) Kind.TU 5 false with
   | some b => decide (-1000 ≤ slackPv K0 b I0.u1 I0.e) | none => false) = true := by decide +kernel
