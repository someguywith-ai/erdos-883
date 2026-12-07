import Erdos883.MidBox
import Erdos883.CnP2Rho
open Erdos883.Mid Erdos883.Asym.Box

def rhoQ (x : ℕ) : ℚ := let p := Erdos883.CnP2.rho2 x; (p.1 : ℚ) / p.2
def clsVals (N : ℕ) (isU : Bool) : Array ℚ :=
  (((List.range (N + 1)).filter (fun x => if isU then (x % 6 == 1 || x % 6 == 5) else x % 6 == 3)).map rhoQ).mergeSort (· ≤ ·) |>.toArray
def mkOS (a : Array ℚ) : OrdStat := ⟨a.size, fun i => a.getD i 0, fun y => (a.toList.filter (· < y)).length⟩
def I0 : Iv := ⟨4801, 6544, 64, 4⟩
def U1 := mkOS (clsVals 4801 true)
def U2 := mkOS (clsVals 6544 true)
def T1 := mkOS (clsVals 4801 false)
def T2 := mkOS (clsVals 6544 false)
def mdl0 : Model := twoSided I0 U1 U2 T1 T2
-- strip min: 58778873/224220 at box 3/20, kl 39/200, rl 3/20
def stripG (kl kh rl rh : ℚ) : List ℚ :=
  let u := I0.u1; let d := min (kh - rl) H; let SH := 4*u
  let c0 : Ctx := ⟨mdl0, u, 400, I0.THR⟩
  let (rs, x, y) := c0.xy kl rh
  let bwin : ℚ × ℚ := (kl - SH - kh, kl - SH); let twin : ℚ × ℚ := (rl - rh - SH, 1 - rh - SH)
  match ctxFor I0 mdl0 (bwin.2 - bwin.1), ctxFor I0 mdl0 (twin.2 - twin.1), x with
  | some cb, some ct, some p => [false, true].map fun o => slackPv K0 (buildWindows cb ct rs p o bwin (some twin) d 0 false) u I0.e * I0.q1
  | _, _, _ => []
#eval stripG (39/200) (40/200) (3/20) (31/200)
#eval (List.range 19).map (fun i => stripPasses I0 mdl0 (i+1))
#eval smallkPasses I0 mdl0
#eval (let rl : ℚ := 0; let rh : ℚ := 1/200; let u := I0.u1; let SH := 4*u; let twin : ℚ × ℚ := (rl - rh - SH, 1 - rh - SH)
  match ctxFor I0 mdl0 (twin.2 - twin.1) with
  | some c => some ((slackPv K0 (buildTOnly c twin (H - rl)) u I0.e - (rh + 2*u)) * I0.q1, c.M)
  | none => none).map (fun p => (Float.ofScientific p.1.num.natAbs false 0 / Float.ofScientific p.1.den false 0, p.2))
