import Erdos883.AsymSpec
import Erdos883.AsymBoxCertP0
import Erdos883.AsymBoxCertP1
import Erdos883.AsymBoxCertP2
import Erdos883.AsymBoxCertP3
import Erdos883.AsymBoxCertP4
/-! G5: compiled evaluation of the kernel checker `oneOK` (binary-search model + fastSlack).
Usage: keval kmin <pi> <hintfile> <start> <end>   (hintfile = ladder output lines)
For each box: try the given (M, option) first, then all options for M = 50, 100, 200, 400;
print the first hint with oneOK = true, and the fast/exact gap. -/
open Erdos883.Asym Erdos883.Asym.Box Erdos883.AsymBoxCert

def plat (pi : ℕ) : Consts × ℕ × ℚ × ℚ × QTree × QTree :=
  match pi with
  | 0 => (KP0, 81578, 256, 34, TU0, TT0)
  | 1 => (KP1, 187891, 512, 34, TU1, TT1)
  | 2 => (KP2, 1113959, 1024, 34, TU2, TT2)
  | 3 => (KP3, 1616615, 1024, 66, TU3, TT3)
  | _ => (KP4, 7159295, 2048, 66, TU4, TT4)

def kindStr : Kind → String | .TU => "TU" | .UU => "UU"
def ratFloat (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

def fastGap (K : Consts) (nref : ℕ) (e thr : ℚ) (TU TT : QTree) (box : ℚ × ℚ × ℚ) (h : Hint) : Option ℚ :=
  (Erdos883.Mid.buildExplicit ⟨mdlF K nref TU TT, 6 / (nref : ℚ), h.1, thr * (6 / (nref : ℚ))⟩
        (boxpar box) h.2.1 h.2.2.1 h.2.2.2).map fun b =>
    (Erdos883.Mid.fastSlack b (6 / (nref : ℚ)) e - K.tail) * (nref : ℚ) / 6

def main (args : List String) : IO Unit := do
  let pi := args[1]!.toNat!
  let (K, nref, e, thr, TU, TT) := plat pi
  -- sanity: the Prop's plateau data
  let (K', nref', e', thr') := plateaus.getD pi (K1, 0, 0, 0)
  if !(nref == nref' && e == e' && thr == thr' && K.eps == K'.eps && K.tail == K'.tail && K.cU == K'.cU
      && K.cT == K'.cT && K.C0 == K'.C0 && K.RES == K'.RES) then
    IO.println "PLATEAU MISMATCH"; return
  let lines ← IO.FS.lines args[2]!
  let st := args[3]!.toNat!
  let en := args[4]!.toNat!
  for ln in lines do
    let w := (ln.splitOn " ").toArray
    let idx := w[1]!.toNat!
    if st ≤ idx ∧ idx < en then
      let ia := w[2]!.toNat!; let ib := w[3]!.toNat!; let ic := w[4]!.toNat!
      let box := gbox ia ib ic
      if isStrip box then
        IO.println s!"{pi} {idx} {ia} {ib} {ic} STRIP"
      else
        let M0 := w[8]!.toNat!
        let k0 := if w[10]! == "TU" then Kind.TU else Kind.UU
        let h0 : Hint := (M0, k0, w[11]!.toNat!, w[12]! == "1")
        let cands : List Hint := h0 :: ([50, 100, 200, 400].flatMap fun M => options.map fun o => (M, o))
        let mut found := false
        if args[0]! == "kone" then
          IO.println s!"{pi} {idx} {ia} {ib} {ic} hint {oneOK K nref e thr TU TT box h0} fastgap {ratFloat ((fastGap K nref e thr TU TT box h0).getD 0)} ladder {w[13]!}"
          found := true
        for h in cands do
          if !found then
            if oneOK K nref e thr TU TT box h then
              found := true
              let g := (fastGap K nref e thr TU TT box h).getD 0
              IO.println s!"{pi} {idx} {ia} {ib} {ic} OK {h.1} {kindStr h.2.1} {h.2.2.1} {if h.2.2.2 then 1 else 0} fastgap {ratFloat g} ladder {w[13]!}"
        if !found then IO.println s!"{pi} {idx} {ia} {ib} {ic} KFAIL"
      (← IO.getStdout).flush
