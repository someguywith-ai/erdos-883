import Erdos883.AsymBox
open Erdos883.Asym.Box
-- Validation of the transcription: P1's binding option ('UU', 3, orient 1) of box (3/5,0,19/20).
def gapAt (n M : ℕ) (e thr : ℚ) (box : ℚ × ℚ × ℚ) (k : Kind) (jj : ℕ) (o : Bool) : Option ℚ :=
  (buildExplicit ⟨{}, 6 / (n : ℚ), M, thr⟩ box k jj o).map
    fun b => slackPv {} b (6 / (n : ℚ)) e * ((n : ℚ) / 6)
#eval gapAt 81578 400 256 34 (3/5, 0, 19/20) Kind.UU 3 true   -- P1: 12134933/2400000
#eval gapAt 81577 400 256 34 (3/5, 0, 19/20) Kind.UU 3 true   -- P1: -258510067/33600000 (best option)
#eval boxes.length                                             -- 12180
#eval (boxes.filter (fun b => isStrip b)).length               -- 19
