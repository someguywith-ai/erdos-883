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
def gap (ia ib ic M : ℕ) (opt : Kind × ℕ × Bool) : Option ℚ :=
  (buildExplicit ⟨mdl0, I0.u1, M, I0.THR⟩ (boxBp I0 ia ib ic) opt.1 opt.2.1 opt.2.2).map
    fun b => slackPv K0 b I0.u1 I0.e * I0.q1
#eval U1.len
#eval (U2.len, T1.len, T2.len, U2.v 0, T2.v 0)
-- M1: box (1/20,0,0): 8537667247927/9386375040, ('TU',5,0), M=12
#eval gap 1 0 0 12 (Kind.TU, 5, false)
-- M1: box (1/20,0,1/20): 8174791815101/8986446000 ('TU',10,0) M=25
#eval gap 1 0 1 25 (Kind.TU, 10, false)
-- worst: (9/10,1/10,19/20) TU 3 0 M 200: 21.06951141459942
#eval (gap 18 2 19 200 (Kind.TU, 3, false)).map (fun q => (q.num : Float) / q.den)
#eval boxCheck I0 mdl0 18 2 19 200 (Kind.TU, 3, false)
