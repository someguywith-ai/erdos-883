import Erdos883.AsymBox
open Erdos883.Asym.Box

/-- best G_pv over all explicit options, in demands (× q = n/6) -/
def bestGap (n M : ℕ) (e thr : ℚ) (box : ℚ × ℚ × ℚ) : List (String × ℚ) :=
  let c : Ctx := ⟨{}, 6 / (n : ℚ), M, thr⟩
  options.filterMap fun (k, jj, o) =>
    match buildExplicit c box k jj o with
    | none => none
    | some b => some (s!"{if k = Kind.TU then "TU" else "UU"} {jj} {o}",
        slackPv {} b (6 / (n : ℚ)) e * ((n : ℚ) / 6))

#eval VALS.length
#eval (VALS.map Prod.snd).sum
#eval (bestGap 81578 400 256 34 (3/5, 0, 19/20)).foldl (fun acc p => if p.2 > acc.2 then p else acc) ("", -1000000)
#eval (bestGap 81577 400 256 34 (3/5, 0, 19/20)).foldl (fun acc p => if p.2 > acc.2 then p else acc) ("", -1000000)
#eval (bestGap 82558 200 256 34 (3/5, 0, 19/20)).foldl (fun acc p => if p.2 > acc.2 then p else acc) ("", -1000000)
#eval (bestGap 7159295 400 2048 66 (7/10, 0, 19/20)).foldl (fun acc p => if p.2 > acc.2 then p else acc) ("", -1000000)
#eval boxes.length
#eval (boxes.filter (fun b => isStrip b)).length
