import Erdos883.AsymSpec
/-! G5: compiled evaluation of the exact `Box.boxCertAt` on every box of every plateau.
Usage: boxeval <plateauIdx 0..4> <startBox> <endBox> <mode>
mode 0: Prop order (Ms = [400,200,100,50]): first M' with a passing option; report best option there.
mode 1: all Ms: report best option per M (for kernel hints). -/
open Erdos883.Asym Erdos883.Asym.Box

def kindStr : Kind → String | .TU => "TU" | .UU => "UU"

def ratStr (q : ℚ) : String := s!"{q.num}/{q.den}"

def ratFloat (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- best (option, slack) over all options at M'. Returns (#built, #pass, best). -/
def bestAt (K : Consts) (nref : ℕ) (e thr : ℚ) (M' : ℕ) (box : ℚ × ℚ × ℚ) :
    ℕ × ℕ × Option ((Kind × ℕ × Bool) × ℚ) := Id.run do
  let mut nb := 0
  let mut np := 0
  let mut best : Option ((Kind × ℕ × Bool) × ℚ) := none
  for opt in options do
    match buildExplicit ⟨K, 6 / (nref : ℚ), M', thr⟩ box opt.1 opt.2.1 opt.2.2 with
    | none => pure ()
    | some b =>
      nb := nb + 1
      let s := slackPv K b (6 / (nref : ℚ)) e
      if 0 ≤ s then np := np + 1
      match best with
      | none => best := some (opt, s)
      | some (_, s') => if s > s' then best := some (opt, s)
  return (nb, np, best)

def fmtBest (nref : ℕ) : Option ((Kind × ℕ × Bool) × ℚ) → String
  | none => "none"
  | some ((k, jj, o), s) =>
    let g := s * (nref : ℚ) / 6
    s!"{kindStr k} {jj} {if o then 1 else 0} {ratFloat g} {ratStr g}"

def litL (l : List (ℚ × ℚ)) : String :=
  "[" ++ ", ".intercalate (l.map fun p => s!"({ratStr p.1}, {ratStr p.2})") ++ "]"

def main (args : List String) : IO Unit := do
  if args[0]! == "lit" then
    IO.println s!"VALS {VALS.length}"
    IO.println (litL VALS)
    IO.println (litL (cumL 2 VALS 0))
    IO.println (litL (cumL 1 VALS 0))
    return
  if args[0]! == "hint" then
    let pi := args[1]!.toNat!
    let (K, nref, e, thr) := plateaus.getD pi (K1, 0, 0, 0)
    let lines ← IO.FS.lines args[2]!
    let st := args[3]!.toNat!
    let en := args[4]!.toNat!
    let bx := boxes.toArray
    for ln in lines do
      let w := (ln.splitOn " ").toArray
      let idx := w[0]!.toNat!
      if st ≤ idx ∧ idx < en then
        let box := bx[idx]!
        let (a, b, c) := box
        let key := s!"{pi} {idx} {(a*20).num} {(b*20).num} {(c*20).num}"
        if isStrip box then
          IO.println s!"{key} STRIP hint {w[5]!}"
        else
          let M' := w[1]!.toNat!
          let kind := if w[2]! == "TU" then Kind.TU else Kind.UU
          let opt : Kind × ℕ × Bool := (kind, w[3]!.toNat!, w[4]! == "1")
          let r := if M' ∈ [400, 200, 100, 50] then
              (buildExplicit ⟨K, 6 / (nref : ℚ), M', thr⟩ box opt.1 opt.2.1 opt.2.2).map
                (fun b => slackPv K b (6 / (nref : ℚ)) e) else none
          match r with
          | some s =>
            if 0 ≤ s then
              IO.println s!"{key} PASS HINT M {M'} best {fmtBest nref (some (opt, s))} p1 {w[5]!}"
            else
              IO.println s!"{key} HINTNEG M {M'} best {fmtBest nref (some (opt, s))} p1 {w[5]!}"
          | none => IO.println s!"{key} HINTNONE M {M'} p1 {w[5]!}"
          (← IO.getStdout).flush
    return
  if args[0]! == "ladder" then
    let pi := args[1]!.toNat!
    let (K, nref, e, thr) := plateaus.getD pi (K1, 0, 0, 0)
    let lines ← IO.FS.lines args[2]!
    let st := args[3]!.toNat!
    let en := args[4]!.toNat!
    let bx := boxes.toArray
    for ln in lines do
      let w := (ln.splitOn " ").toArray
      let idx := w[0]!.toNat!
      if st ≤ idx ∧ idx < en then
        let box := bx[idx]!
        let (a, b, c) := box
        let key := s!"{pi} {idx} {(a*20).num} {(b*20).num} {(c*20).num}"
        if isStrip box then
          IO.println s!"{key} STRIP hint {w[5]!}"
        else
          let kind := if w[2]! == "TU" then Kind.TU else Kind.UU
          let opt : Kind × ℕ × Bool := (kind, w[3]!.toNat!, w[4]! == "1")
          let mut done := false
          for M' in [50, 100, 200, 400] do
            if !done then
              match buildExplicit ⟨K, 6 / (nref : ℚ), M', thr⟩ box opt.1 opt.2.1 opt.2.2 with
              | none => pure ()
              | some b =>
                let s := slackPv K b (6 / (nref : ℚ)) e
                if 0 ≤ s then
                  done := true
                  IO.println s!"{key} PASS LADDER M {M'} best {fmtBest nref (some (opt, s))} p1 {w[5]!}"
          if !done then
            for M' in [400, 200, 100, 50] do
              if !done then
                let (nb, np, best) := bestAt K nref e thr M' box
                if np > 0 then
                  done := true
                  IO.println s!"{key} PASS SEARCH M {M'} best {fmtBest nref best} built {nb} pass {np} p1 {w[5]!}"
            if !done then IO.println s!"{key} FAIL p1 {w[5]!}"
          (← IO.getStdout).flush
    return
  if args[0]! == "prof" then
    let pi := args[1]!.toNat!
    let bi := args[2]!.toNat!
    let (K, nref, e, thr) := plateaus.getD pi (K1, 0, 0, 0)
    let box := boxes.getD bi (0,0,0)
    for M' in [50, 100, 200, 400] do
      let t0 ← IO.monoMsNow
      let mut nb := 0
      let mut tot := 0
      for opt in options do
        match buildExplicit ⟨K, 6 / (nref : ℚ), M', thr⟩ box opt.1 opt.2.1 opt.2.2 with
        | none => pure ()
        | some b => nb := nb + 1; tot := tot + b.items.length
      let t1 ← IO.monoMsNow
      let (_, np, best) := bestAt K nref e thr M' box
      let t2 ← IO.monoMsNow
      IO.println s!"M {M'} built {nb} items {tot} buildms {t1-t0} build+slack ms {t2-t1} np {np} {fmtBest nref best}"
    return
  let pi := args[0]!.toNat!
  let st := args[1]!.toNat!
  let en := args[2]!.toNat!
  let mode := args[3]!.toNat!
  let (K, nref, e, thr) := plateaus.getD pi (K1, 0, 0, 0)
  let bs := (boxes.drop st).take (en - st)
  let mut idx := st
  for box in bs do
    let (a, b, c) := box
    let key := s!"{pi} {idx} {(a*20).num} {(b*20).num} {(c*20).num}"
    if isStrip box then
      IO.println s!"{key} STRIP"
    else if mode == 0 then
      let mut done := false
      for M' in [400, 200, 100, 50] do
        if !done then
          let (nb, np, best) := bestAt K nref e thr M' box
          if np > 0 then
            done := true
            IO.println s!"{key} PASS M {M'} built {nb} pass {np} best {fmtBest nref best}"
      if !done then IO.println s!"{key} FAIL"
    else
      let mut line := key
      for M' in [50, 100, 200, 400] do
        let (nb, np, best) := bestAt K nref e thr M' box
        line := line ++ s!" | M {M'} {nb} {np} {fmtBest nref best}"
      IO.println line
    (← IO.getStdout).flush
    idx := idx + 1
