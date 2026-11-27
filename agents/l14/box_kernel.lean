import Erdos883.AsymBox
open Erdos883.Asym.Box
-- kernel timing probe: one (box, option) of the n0 certificate, M = 50 (small) to calibrate
def bOpt (M : ℕ) : Option Built :=
  buildExplicit ⟨{}, 6 / (81578 : ℚ), M, 34⟩ (3/5, 0, 19/20) Kind.UU 3 false
set_option maxRecDepth 1000000 in
theorem probe50 : (match bOpt 50 with | some b => decide (0 ≤ slackPv {} b (6 / (81578:ℚ)) 256) | none => false) = true := by
  decide +kernel
