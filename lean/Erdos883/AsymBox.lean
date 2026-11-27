import Erdos883.AsymCRT
import Erdos883.Lists

/-!
# Asymptotic certificate: the box model of P1 (`agents/p1/p1core.py`), transcribed (L14)

Computable definitions only (no proofs). This is a line-by-line transcription of the
explicit-defect model `build_explicit` and of the per-threshold certified slack `slack_pv` of
`p1core.py` (exact rationals). It makes the statement "the box certificate passes at the
reference point" (`boxCertAt`) a precise Lean proposition. The bulk model is not transcribed:
it is logically redundant (U2 F2, manuscript Section 9.6).

All quantities are in units of `q = n/6`; `u = 1/q = 6/n`.

Validation: `#eval` of `slackPv` on the binding box `(3/5, 0, 19/20)` at `n = 81,578`, `M = 400`,
option `('UU', 3, ·)` reproduces P1's exact gap `12134933/2400000` demands (see
`agents/l14/box_eval2.lean`; P1 reports `('UU', 3, 1)`).
-/

namespace Erdos883.Asym.Box

open Erdos883.Asym

/-- Box side `h = 1/20`. -/
def H : ℚ := 1 / 20

/-- Constants of the certificate (P1's values by default). -/
structure Consts where
  cU : ℚ := 533
  cT : ℚ := 799
  eps : ℚ := 61 / 10 ^ 7
  C0 : ℚ := 6
  tail : ℚ := 35 / 10 ^ 6
  RES : ℚ := 16

/-- `(certified value, density)` for every signature `S ⊆ P31`:
value `max(1/2, (9/10) ρ31(S))`, density `dens S`. -/
def sigPairs : List (ℚ × ℚ) := tab ps31 (fun S => (max (1 / 2) (9 / 10 * Sieve.rhoS S), dens S))

/-- Merge adjacent equal values of a sorted list, adding their masses. -/
def mergeEq : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => []
  | (v, m) :: r =>
    match mergeEq r with
    | [] => [(v, m)]
    | (v', m') :: r' => if v = v' then (v, m + m') :: r' else (v, m) :: (v', m') :: r'

/-- Sorted distinct certified values with their densities (`VALS` in `p1core`). -/
def VALS : List (ℚ × ℚ) := mergeEq (sigPairs.insertionSort (fun a b => a.1 ≤ b.1))

/-- Cumulative masses: `(v, tot · mass{values ≤ v})`. -/
def cumL (tot : ℚ) : List (ℚ × ℚ) → ℚ → List (ℚ × ℚ)
  | [], _ => []
  | (v, m) :: r, acc => (v, acc + tot * m) :: cumL tot r (acc + tot * m)

/-- Model quantile (left inverse of the model CDF with an atom `a` at `1/2`):
`Q(s) = min {v : a + tot · mass{≤ v} ≥ s}`, or the largest value `9/10` if none. -/
def Qm (a tot s : ℚ) : ℚ :=
  match (cumL tot VALS 0).find? (fun p => decide (s ≤ a + p.2)) with
  | some p => p.1
  | none => 9 / 10

/-- Model mass of values `< y` (atom included when `y > 1/2`). -/
def Fm (a tot y : ℚ) : ℚ :=
  if y ≤ 1 / 2 then 0 else a + tot * ((VALS.filter (fun p => decide (p.1 < y))).map Prod.snd).sum

/-- Cell values `Q(lo + w i)`, `i < M`, `w = (hi - lo)/M`; empty if `hi ≤ lo`. -/
def cells (a tot lo hi : ℚ) (M : ℕ) : List ℚ × ℚ :=
  if hi ≤ lo then ([], 0) else
    let w := (hi - lo) / M
    ((List.range M).map (fun i => Qm a tot (lo + w * i)), w)

/-- Heavy-first interleave `x_N, x_1, x_{N-1}, x_2, …` (`iseq` in `p1core`). -/
def iseq (l : List ℚ) : List ℚ :=
  (List.range l.length).map (fun k => l.getD (Erdos883.ilIdx l.length k) 0)

def pos0 (x : ℚ) : ℚ := max x 0

/-- The candidate defect-partner values `X = {1/2 + i/100 : i ≤ 50}`. -/
def Xgrid : List ℚ := (List.range 51).map (fun i => 1 / 2 + (i : ℚ) / 100)

/-- Structural context at `u = 1/q` with `M` cells. -/
structure Ctx where
  K : Consts
  u : ℚ
  M : ℕ
  THRcoef : ℚ

namespace Ctx
def aU (c : Ctx) : ℚ := 6 * c.K.eps + c.K.cU * c.u
def aT (c : Ctx) : ℚ := 6 * c.K.eps + c.K.cT * c.u
def SH (c : Ctx) : ℚ := 4 * c.u
def THR (c : Ctx) : ℚ := c.THRcoef * c.u
def NMIN (c : Ctx) : ℚ := (c.M + 2) * c.u
def QU (c : Ctx) (s : ℚ) : ℚ := Qm c.aU 2 s
def QT (c : Ctx) (s : ℚ) : ℚ := Qm c.aT 1 s
def FmU (c : Ctx) (y : ℚ) : ℚ := Fm c.aU 2 y
def FmT (c : Ctx) (y : ℚ) : ℚ := Fm c.aT 1 y

/-- `(rs, x, y)`: the value of `u*` and the largest admissible defect-partner values. -/
def xy (c : Ctx) (kl rh : ℚ) : ℚ × Option ℚ × Option ℚ :=
  let rs := c.QU kl
  let okx := Xgrid.filter (fun x => decide (rs - c.FmT x - rh > c.THR))
  let oky := Xgrid.filter (fun y => decide (kl - c.FmU y - 2 * (1 - rs) > c.THR))
  (rs, okx.getLast?, oky.getLast?)
end Ctx

/-- The box `(a,b,c)` grid of P1 (12,180 boxes): `a ∈ {1/20,…,39/20}`, `b < min(a+h,1)`,
`c < 1`, all multiples of `1/20`. -/
def boxes : List (ℚ × ℚ × ℚ) :=
  (List.range 39).flatMap fun ia =>
    (List.range 20).flatMap fun ib =>
      (List.range 20).filterMap fun ic =>
        let a : ℚ := (ia + 1 : ℕ) / 20
        let b : ℚ := (ib : ℕ) / 20
        let c : ℚ := (ic : ℕ) / 20
        if b < min (a + H) 1 then some (a, b, c) else none

/-- `boxpar`: `(kl, rh, dE, dS, muh, jlo, jhi)`. -/
def boxpar (box : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  let (a, b, c) := box
  let kl := a
  let kh := a + H
  let rl := b
  let rh := min (min (b + H) kh) 1
  let muh := c + H
  let d := kh - rl
  let dE := min d 2
  let dS := min (d - dE) 1
  let jlo := max 0 (muh - (1 - rh))
  let jhi := min kl muh
  (kl, rh, dE, dS, muh, jlo, jhi)

/-- Strip boxes (handled by O3's strip theorem): `jhi < jlo`. -/
def isStrip (box : ℚ × ℚ × ℚ) : Bool :=
  let (_, _, _, _, _, jlo, jhi) := boxpar box
  decide (jhi < jlo)

/-- An item of the Hall list: `(LB, fixed weight, number of unit-weight demands)`. -/
abbrev Item := ℚ × ℚ × ℕ

/-- A built option: items, chain tags `(family, parity, position)`, deficit `D`. -/
structure Built where
  items : List Item
  tags : List (Option (ℕ × ℕ × ℕ))
  D : ℚ

inductive Kind | TU | UU
deriving DecidableEq

/-- `build_explicit` of `p1core.py` (explicit-defect model). -/
def buildExplicit (c : Ctx) (box : ℚ × ℚ × ℚ) (kind : Kind) (jj : ℕ) (orient : Bool) :
    Option Built :=
  let (kl, rh, dE, dS, muh, jlo, jhi) := boxpar box
  if jhi < jlo then none else
  let j := jlo + (jhi - jlo) * (jj : ℚ) / 12
  let t := muh - j
  let u := c.u
  let M := c.M
  if t > 1 - rh ∨ t < 0 then none else
  if t ≥ 2 * u ∧ t ≥ 1 - rh - 2 * u ∧ (3 / 4 - dE - dS) < 1 / 5 then none else
  if j ≥ kl - 2 * u ∧ (1 / 2 - dE) < 1 / 5 then none else
  if kind = Kind.UU ∧ j < 2 * u then none else
  if kind = Kind.TU ∧ j < u then none else
  let (rs, xo, yo) := c.xy kl rh
  match (if kind = Kind.TU then xo else yo) with
  | none => none
  | some p =>
  let nb : ℚ := if j ≥ 3 * u then j else 0
  if nb > 0 ∧ nb < c.NMIN then none else
  if t > 0 ∧ t < c.NMIN then none else
  let (bx, bw) := if nb > 0 then cells c.aU 2 (kl - c.SH - nb) (kl - c.SH) M else ([], 0)
  let uut0 : Bool := kind = Kind.UU ∧ t = 0
  let (bpath, bend) : List ℚ × ℚ :=
    if 2 ≤ bx.length then ([rs] ++ iseq bx.dropLast ++ [bx.getLastD 0], bx.getLastD 0)
    else if bx.length = 1 then ([rs, bx.getD 0 0], bx.getD 0 0)
    else ([rs], rs)
  let bpath := if uut0 then [p] ++ iseq bx ++ [rs] else bpath
  -- bridge items
  let pp := List.zipWith (· * ·) bpath bpath.tail
  let L := pp.length
  let bitems : List (Item × Option (ℕ × ℕ × ℕ)) :=
    (List.range L).map fun i =>
      let pr := pp.getD i 0
      let lb := pos0 (3 * pr - dE - dS) + pos0 (pr - rh - t)
      let isEnd := i = 0 ∨ (i = L - 1 ∧ L > 1)
      let it : Item := if isEnd ∨ bw = 0 then (lb, 0, 1) else (lb, bw, 0)
      let tg := if 1 ≤ i ∧ i + 2 ≤ L then some (0, (i - 1) % 2, (i - 1) / 2) else none
      (it, tg)
  let bitems := if bpath.length > 1 then bitems else []
  -- T-block items
  if t > 0 then
    let (tx, tw) := cells c.aT 1 (1 - rh - t - c.SH) (1 - rh - c.SH) M
    let s0 := iseq tx
    let s1 := if orient then s0.reverse else s0
    let sq := [p] ++ s1 ++ [bend]
    let pe := List.zipWith (· * ·) sq sq.tail
    let Lt := pe.length
    let Ls := s0.length
    let titems : List (Item × Option (ℕ × ℕ × ℕ)) :=
      (List.range Lt).map fun i =>
        let pr := pe.getD i 0
        let lb := 2 * pr - dE
        if i = 0 ∨ i = Lt - 1 then ((lb, 0, 1), none)
        else
          let ii := if orient then (Ls - 2) - (i - 1) else i - 1
          ((lb, tw, 0), some (1, ii % 2, ii / 2))
    let all := bitems ++ titems
    some ⟨all.map Prod.fst, all.map Prod.snd,
      (if uut0 then nb / M else 2 * nb / M) + t / M⟩
  else if kind = Kind.TU then none
  else
    some ⟨bitems.map Prod.fst, bitems.map Prod.snd,
      (if uut0 then nb / M else 2 * nb / M) + t / M⟩

/-- Number of maximal runs of `{position : LB ≤ v}` in one chain (list of LBs in position
order). -/
def runsChain (v : ℚ) : List ℚ → Option ℚ → ℕ
  | [], _ => 0
  | lb :: r, prev =>
    (if (decide (lb ≤ v) && (match prev with | none => true | some p => decide (v < p))) then 1 else 0) + runsChain v r (some lb)

/-- `RUNS(v)`: sum over the four chains `(family, parity)` of the run counts. -/
def runsAt (b : Built) (v : ℚ) : ℕ :=
  let pairs := (b.items.zip b.tags).filterMap fun (it, tg) =>
    match tg with
    | some (f, par, pos) => some ((f, par), pos, it.1)
    | none => none
  ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (ℕ × ℕ)).foldl (fun acc ch =>
    let lst := ((pairs.filter (fun p => p.1 = ch)).map (fun p => (p.2.1, p.2.2))).insertionSort
      (fun x y => x.1 ≤ y.1)
    acc + runsChain v (lst.map Prod.snd) none) 0

/-- Mass and unit count of the items with `LB ≤ v`. -/
def massBelow (b : Built) (v : ℚ) : ℚ × ℕ :=
  b.items.foldl (fun acc it => if it.1 ≤ v then (acc.1 + it.2.1, acc.2 + it.2.2) else acc) (0, 0)

/-- **Per-threshold certified slack** `G_pv` (`slack_pv` in `p1core.py`), in `q`-units, at weight
parameter `uw`, with inclusion–exclusion error `e = 2^{W2}`:
`min_v [v - Mass(v) - (#unit(v) + RUNS(v) + C0) uw] - D - (e + RES) uw - τ`. -/
def slackPv (K : Consts) (b : Built) (uw e : ℚ) : ℚ :=
  let vals := b.items.map fun it =>
    let mb := massBelow b it.1
    it.1 - mb.1 - (mb.2 : ℚ) * uw - ((runsAt b it.1 : ℚ) + K.C0) * uw
  (vals.foldl min (vals.headD 0)) - b.D - (e + K.RES) * uw - K.tail

/-- All explicit options `(kind, jj, orientation)`. -/
def options : List (Kind × ℕ × Bool) :=
  (List.range 13).flatMap fun jj =>
    [Kind.TU, Kind.UU].flatMap fun k => [false, true].map fun o => (k, jj, o)

/-- **Box certificate at a reference point** (explicit model): with `u = 6/nref`, inclusion–
exclusion error `e` and existence-threshold coefficient `thr`, every non-strip box has, for
some admissible cell count `M' ∈ Ms`, an option whose certified slack is `≥ 0`. -/
def boxCertAt (K : Consts) (nref : ℕ) (e thr : ℚ) (Ms : List ℕ) : Prop :=
  ∀ box ∈ boxes, isStrip box = true ∨
    ∃ M' ∈ Ms, ∃ opt ∈ options, ∃ b : Built,
      buildExplicit ⟨K, 6 / (nref : ℚ), M', thr⟩ box opt.1 opt.2.1 opt.2.2 = some b ∧
      0 ≤ slackPv K b (6 / (nref : ℚ)) e

end Erdos883.Asym.Box
