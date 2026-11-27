import Erdos883.AsymBox

/-!
# Mid range `[4801, 81578]`: M1's interval-exact box model, transcribed (F1)

Computable definitions only (no proofs). This is a line-by-line transcription of
`agents/m1/m1core.py` (`TwoSidedDist`, `Ctx`, `boxpar_gen`, `build_explicit`, `build_windows`,
`build_tonly`), of the per-box pass criterion of `m1run.py` (`G_pv ≥ 0` and the tight-option side
condition `side_ok`), of the strip sub-box criterion of `m1strip.py` (`subbox`) and of the
small-`κ` criterion of `m1smallk.py`. Exact rational arithmetic throughout.

The certified slack is P1's `G_pv`, reused verbatim from `AsymBox.lean` (`Box.slackPv`) with the
constants `C0 = 6`, `RES = 16`, `τ = 0` (`K0`); the Hall items are the `Box.Built` records.

The socket-value model is **abstract** (`Model`: two quantile functions and two mass functions);
the two-sided order-statistic model of M1 (`twoSided`) is one instance, built from order-statistic
data `OrdStat` (exact sorted `ρ` lists, or kernel-checked lower-bound tables).

All quantities are in units of `q = n/6`; the interval constants are evaluated at `u₁ = 6/N₁`.
-/

namespace Erdos883.Mid

open Erdos883.Asym.Box

/-! ## Intervals -/

/-- An interval `[N1, N2]` of `n` with its constants: `e = 2^{W₂(N₂)}` (inclusion–exclusion
error) and `W = W(N₂)` (max number of distinct primes `≥ 5` of an `a ≤ N₂`). -/
structure Iv where
  N1 : ℕ
  N2 : ℕ
  e : ℕ
  W : ℕ
deriving DecidableEq, Repr

/-- M1's seven intervals (`agents/m1/run_all.sh`); they cover `[4801, 81578]` and respect the
`W₂` breakpoints `6545` (`W₂ = 7`) and `33649` (`W₂ = 8`). `W(N₂) = 4` throughout. -/
def ivs : List Iv :=
  [⟨4801, 6544, 64, 4⟩, ⟨6545, 10000, 128, 4⟩, ⟨10000, 16000, 128, 4⟩, ⟨16000, 25000, 128, 4⟩,
   ⟨25000, 33648, 128, 4⟩, ⟨33649, 50000, 256, 4⟩, ⟨50000, 81578, 256, 4⟩]

namespace Iv
/-- `u₁ = 6/N₁` (the largest `u` on the interval). -/
def u1 (I : Iv) : ℚ := 6 / (I.N1 : ℚ)
def q1 (I : Iv) : ℚ := (I.N1 : ℚ) / 6
def q2 (I : Iv) : ℚ := (I.N2 : ℚ) / 6
/-- Existence-threshold coefficient `2^{max(5, W)} + 2` (`= 34`). -/
def thrc (I : Iv) : ℕ := 2 ^ max 5 I.W + 2
def THR (I : Iv) : ℚ := (I.thrc : ℚ) * I.u1
end Iv

/-! ## The abstract model -/

/-- A socket-value model (in `q`-units): quantiles `QU`, `QT` (value at position `s`) and
masses `FU`, `FT` (mass of values `< y`) of the units `U` and of `T = {x ≡ 3 mod 6}`. -/
structure Model where
  QU : ℚ → ℚ
  QT : ℚ → ℚ
  FU : ℚ → ℚ
  FT : ℚ → ℚ

/-- Order-statistic data of one class at one `N`: length, the ascending values (0-based) and the
count of values `< y`. -/
structure OrdStat where
  len : ℕ
  v : ℕ → ℚ
  cnt : ℚ → ℕ

/-- M1's two-sided model quantile (`TwoSidedDist.Q`), class constants `(c, θ)` = `(2, 2/3)` (U)
or `(1, 1/2)` (T): `max(B(s), T(s))`, `B(s) = v^{(N₂)}_{max(1,⌈s q₁⌉)}` (capped at the length),
`T(s) = v^{(N₁)}_{N_X(N₁)+1-i_max(s)}`, `i_max(s) = ⌊(c - s) q̄ + 1 + θ⌋`. -/
def tsQ (c θ q1 q2 : ℚ) (d1 d2 : OrdStat) (s : ℚ) : ℚ :=
  let b := if s ≤ 0 then d2.v 0 else d2.v ((min (max (-Rat.floor (-(s * q1))) 1) (d2.len : ℤ)).toNat - 1)
  let imax : ℤ := Rat.floor ((c - s) * (if s ≤ c then q2 else q1) + 1 + θ)
  let t := if imax ≤ 0 then d1.v (d1.len - 1) else
    let idx : ℤ := (d1.len : ℤ) + 1 - imax
    if 1 ≤ idx then d1.v (idx.toNat - 1) else d2.v 0
  max b t

/-- M1's two-sided model mass (`TwoSidedDist.Fm`):
`min(#{v^{(N₂)} < y}, #{v^{(N₁)} < y} + N_X(N₂) - N_X(N₁)) / q₁`. -/
def tsF (q1 : ℚ) (d1 d2 : OrdStat) (y : ℚ) : ℚ :=
  ((min (d2.cnt y) (d1.cnt y + (d2.len - d1.len)) : ℕ) : ℚ) / q1

/-- The two-sided interval model of `I` from order statistics at `N₁` and `N₂`. -/
def twoSided (I : Iv) (U1 U2 T1 T2 : OrdStat) : Model where
  QU := tsQ 2 (2 / 3) I.q1 I.q2 U1 U2
  QT := tsQ 1 (1 / 2) I.q1 I.q2 T1 T2
  FU := tsF I.q1 U1 U2
  FT := tsF I.q1 T1 T2

/-! ## Context and Hall-list builders (`m1core.py`) -/

/-- `P1`'s constants with `τ = 0` (`C0 = 6`, `RES = 16`); only these three fields are read by
`Box.slackPv`. -/
def K0 : Consts := { C0 := 6, RES := 16, tail := 0 }

/-- Context: model, `u`, number of cells `M`, existence threshold `THR` (`q`-units). -/
structure Ctx where
  mdl : Model
  u : ℚ
  M : ℕ
  THR : ℚ

namespace Ctx
def SH (c : Ctx) : ℚ := 4 * c.u
def NMIN (c : Ctx) : ℚ := ((c.M : ℚ) + 2) * c.u

/-- Cell values `Q(lo + w i)`, `i < M`, `w = (hi - lo)/M`; empty if `hi ≤ lo`. -/
def cells (c : Ctx) (Q : ℚ → ℚ) (lo hi : ℚ) : List ℚ × ℚ :=
  if hi ≤ lo then ([], 0) else
    let w := (hi - lo) / c.M
    ((List.range c.M).map (fun i => Q (lo + w * i)), w)

/-- `(rs, x, y)`: the socket value of `u*` and the largest admissible defect-partner values. -/
def xy (c : Ctx) (kl rh : ℚ) : ℚ × Option ℚ × Option ℚ :=
  let rs := c.mdl.QU kl
  let okx := Xgrid.filter (fun x => decide (rs - c.mdl.FT x - rh > c.THR))
  let oky := Xgrid.filter (fun y => decide (kl - c.mdl.FU y - 2 * (1 - rs) > c.THR))
  (rs, okx.getLast?, oky.getLast?)
end Ctx

/-- `boxpar_gen`: box `[kl,kh] × [rl,rh] × (·, muh]` ↦ `(kl, rh, dE, dS, muh, jlo, jhi)`. -/
def boxparGen (kl kh rl rh muh : ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  let rh := min (min rh kh) 1
  let d := kh - rl
  let dE := min d 2
  let dS := min (d - dE) 1
  let jlo := max 0 (muh - (1 - rh))
  let jhi := min kl muh
  (kl, rh, dE, dS, muh, jlo, jhi)

/-- `build_explicit` of `m1core.py` (P1's explicit-defect Hall list, abstract model). -/
def buildExplicit (c : Ctx) (bp : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) (kind : Kind) (jj : ℕ)
    (orient : Bool) : Option Built :=
  let (kl, rh, dE, dS, muh, jlo, jhi) := bp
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
  let (bx, bw) := if nb > 0 then c.cells c.mdl.QU (kl - c.SH - nb) (kl - c.SH) else ([], 0)
  let uut0 : Bool := kind = Kind.UU ∧ t = 0
  let (bpath, bend) : List ℚ × ℚ :=
    if 2 ≤ bx.length then ([rs] ++ iseq bx.dropLast ++ [bx.getLastD 0], bx.getLastD 0)
    else if bx.length = 1 then ([rs, bx.getD 0 0], bx.getD 0 0)
    else ([rs], rs)
  let bpath := if uut0 then [p] ++ iseq bx ++ [rs] else bpath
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
  if t > 0 then
    let (tx, tw) := c.cells c.mdl.QT (1 - rh - t - c.SH) (1 - rh - c.SH)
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

/-- `build_windows` of `m1core.py`: the same Hall list on prescribed windows (bridge window
`bwin`, block window `twin`, `none` for `t = 0`), with the `T`-link term dropped. The bridge
cells use `cb`, the block cells `ct`. -/
def buildWindows (cb ct : Ctx) (rs p : ℚ) (orient : Bool) (bwin : ℚ × ℚ)
    (twin : Option (ℚ × ℚ)) (dE dS : ℚ) (uut0 : Bool) : Built :=
  let (bx, bw) := cb.cells cb.mdl.QU bwin.1 bwin.2
  let nb := bwin.2 - bwin.1
  let (bpath, bend) : List ℚ × ℚ :=
    if 2 ≤ bx.length then ([rs] ++ iseq bx.dropLast ++ [bx.getLastD 0], bx.getLastD 0)
    else if bx.length = 1 then ([rs, bx.getD 0 0], bx.getD 0 0)
    else ([rs], rs)
  let bpath := if uut0 then [p] ++ iseq bx ++ [rs] else bpath
  let pp := List.zipWith (· * ·) bpath bpath.tail
  let L := pp.length
  let bitems : List (Item × Option (ℕ × ℕ × ℕ)) :=
    (List.range L).map fun i =>
      let pr := pp.getD i 0
      let lb := pos0 (3 * pr - dE - dS)
      let isEnd := i = 0 ∨ (i = L - 1 ∧ L > 1)
      let it : Item := if isEnd ∨ bw = 0 then (lb, 0, 1) else (lb, bw, 0)
      let tg := if 1 ≤ i ∧ i + 2 ≤ L then some (0, (i - 1) % 2, (i - 1) / 2) else none
      (it, tg)
  let bitems := if bpath.length > 1 then bitems else []
  let (titems, tl) : List (Item × Option (ℕ × ℕ × ℕ)) × ℚ :=
    match twin with
    | none => ([], 0)
    | some tw0 =>
      if uut0 then ([], 0) else
      let (tx, tw) := ct.cells ct.mdl.QT tw0.1 tw0.2
      let s0 := iseq tx
      let s1 := if orient then s0.reverse else s0
      let sq := [p] ++ s1 ++ [bend]
      let pe := List.zipWith (· * ·) sq sq.tail
      let Lt := pe.length
      let Ls := s0.length
      ((List.range Lt).map fun i =>
        let pr := pe.getD i 0
        let lb := 2 * pr - dE
        if i = 0 ∨ i = Lt - 1 then ((lb, 0, 1), none)
        else
          let ii := if orient then (Ls - 2) - (i - 1) else i - 1
          ((lb, tw, 0), some (1, ii % 2, ii / 2)), tw0.2 - tw0.1)
  let all := bitems ++ titems
  ⟨all.map Prod.fst, all.map Prod.snd,
    (if uut0 then nb / cb.M else 2 * nb / cb.M) + tl / ct.M⟩

/-- `build_tonly` of `m1core.py`: the bulk-shape `T`-only interleave on the window `twin`. -/
def buildTOnly (c : Ctx) (twin : ℚ × ℚ) (dE : ℚ) : Built :=
  let (tx, tw) := c.cells c.mdl.QT twin.1 twin.2
  let s := iseq tx
  let its : List (Item × Option (ℕ × ℕ × ℕ)) :=
    (List.range (s.length - 1)).map fun i =>
      ((2 * (s.getD i 0 * s.getD (i + 1) 0) - dE, tw, 0), some (1, i % 2, i / 2))
  ⟨its.map Prod.fst, its.map Prod.snd, (twin.2 - twin.1) / c.M⟩

/-! ## The box regime (`m1run.py`) -/

def H : ℚ := 1 / 20

/-- Cell numbers tried per box. -/
def Ms : List ℕ := [400, 200, 100, 50, 25, 12]

/-- Box parameters of grid box `(ia, ib, ic)` (`(a,b,c) = (ia,ib,ic)/20`); the last `κ`-box is
closed at `2 + u₁` (M1's boundary lemma; harmless for `κ ≤ 2`). -/
def boxBp (I : Iv) (ia ib ic : ℕ) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  let a : ℚ := (ia : ℚ) / 20
  let b : ℚ := (ib : ℚ) / 20
  let c : ℚ := (ic : ℚ) / 20
  let kh := if a + H < 2 then a + H else 2 + I.u1
  boxparGen a kh b (b + H) (c + H)

/-- Maximum of `RUNS(v)` over the item thresholds. -/
def runsMax (b : Built) : ℕ := (b.items.map fun it => runsAt b it.1).foldl max 0

/-- The tight-option side condition (`m1run.side_ok`):
`q₁/5 - 2 ≥ e + RES + C0 + max_v RUNS(v) + q₁ D`. -/
def sideOK (I : Iv) (b : Built) : Bool :=
  decide (I.q1 / 5 - 2 ≥ (I.e : ℚ) + 16 + 6 + (runsMax b : ℚ) + I.q1 * b.D)

/-- The certified slack `G_pv` of a Hall list on the interval `I` (`u = u₁`, `e`, `C0 = 6`,
`RES = 16`, `τ = 0`). -/
def slackI (I : Iv) (b : Built) : ℚ := slackPv K0 b I.u1 I.e

/-- One (box, `M`, option) check with a slack function `sl` (generic form). -/
def boxCheckG (sl : Built → ℚ) (I : Iv) (mdl : Model) (ia ib ic M : ℕ) (opt : Kind × ℕ × Bool) :
    Bool :=
  match buildExplicit ⟨mdl, I.u1, M, I.THR⟩ (boxBp I ia ib ic) opt.1 opt.2.1 opt.2.2 with
  | none => false
  | some b => decide (0 ≤ sl b) && sideOK I b

/-- One (box, `M`, option) check: the option builds, `G_pv ≥ 0`, and the side condition holds. -/
def boxCheck (I : Iv) (mdl : Model) (ia ib ic M : ℕ) (opt : Kind × ℕ × Bool) : Bool :=
  boxCheckG (slackI I) I mdl ia ib ic M opt

/-! ## The strip (`m1strip.py`) -/

/-- `ctx_for(len)`: the largest `M ≤ 400` with `len ≥ (M + 2) u₁`, if `≥ 2`. -/
def ctxFor (I : Iv) (mdl : Model) (len : ℚ) : Option Ctx :=
  let M : ℤ := min 400 (Rat.floor (len * I.q1) - 2)
  if M < 2 then none else some ⟨mdl, I.u1, M.toNat, I.THR⟩

/-- Max of a list of optional reals that are present (`none` if none present). -/
def optMax (l : List (Option ℚ)) : Option ℚ :=
  l.foldl (fun acc o => match acc, o with
    | none, o => o
    | some a, none => some a
    | some a, some b => some (max a b)) none

/-- `some g` with `g ≥ 0`. -/
def okG (o : Option ℚ) : Bool :=
  match o with
  | some g => decide (0 ≤ g)
  | none => false

/-- Slack values of the options built from partner `p` (none if `p` is absent). -/
def gList (sl : Built → ℚ) (p : Option ℚ) (os : List Bool) (mk : ℚ → Bool → Built) :
    List (Option ℚ) :=
  match p with
  | none => []
  | some q => os.map fun o => some (sl (mk q o))

/-- A context with `M` cells for a window of length `len`, if `2 ≤ M ≤ 400` (as in M1) and the Cell-Lemma
window condition `(M + 2) u₁ ≤ len` holds (M1's `ctx_for`, `M = min(400, ⌊len q₁⌋ - 2)`, is the
largest admissible `M`). -/
def ctxForM (I : Iv) (mdl : Model) (M : ℕ) (len : ℚ) : Option Ctx :=
  if 2 ≤ M ∧ M ≤ 400 ∧ ((M : ℚ) + 2 ≤ len * I.q1) then some ⟨mdl, I.u1, M, I.THR⟩ else none

/-- `subbox` of `m1strip.py`: strip sub-box `κ ∈ [kl,kh]`, `ρ_T ∈ [rl,rh]`, `μ > mulo`
(generic in the slack function `sl`), with `Mb` cells in the bridge window and `Mt` in the block
window (M1 takes the largest admissible `M ≤ 400` per window; any admissible `M` is sound). Instances with `t ≥ 1` need the
best of TU/UU (both orientations) `≥ 0`; if `t = 0` is possible (`kh ≥ mulo`), also the best of
TU/UU₀. -/
def stripSubG (sl : Built → ℚ) (I : Iv) (mdl : Model) (Mb Mt : ℕ) (kl kh rl rh mulo : ℚ) : Bool :=
  let u := I.u1
  let d := min (kh - rl) H
  let SH := 4 * u
  let c0 : Ctx := ⟨mdl, u, 400, I.THR⟩
  let (rs, x, y) := c0.xy kl rh
  let bwin : ℚ × ℚ := (kl - SH - kh, kl - SH)
  let twin : ℚ × ℚ := (rl - rh - SH, 1 - rh - SH)
  match ctxForM I mdl Mb (bwin.2 - bwin.1), ctxForM I mdl Mt (twin.2 - twin.1) with
  | some cb, some ct =>
    let mkW (tw : Option (ℚ × ℚ)) (uut0 : Bool) (q : ℚ) (o : Bool) : Built :=
      buildWindows cb ct rs q o bwin tw d 0 uut0
    let gTU := gList sl x [false, true] (mkW (some twin) false)
    let gUU := gList sl y [false, true] (mkW (some twin) false)
    let gUU0 := gList sl y [false] (mkW none true)
    okG (optMax (gTU ++ gUU)) && (!decide (kh ≥ mulo) || okG (optMax (gTU ++ gUU0)))
  | _, _ => false

/-- All `1/200` sub-boxes of the strip box `(a, a, 19/20)`, `a = ia/20` (`m1strip.py` main loop). -/
def stripSubs (ia : ℕ) : List (ℚ × ℚ × ℚ × ℚ) :=
  let a : ℚ := (ia : ℚ) / 20
  let b := a
  let g : ℚ := 1 / 200
  (List.range 10).flatMap fun i =>
    let kl := a + g * i
    let kh := kl + g
    ((List.range 10).filter (fun j => decide (b + g * j < min (b + H) kh))).map fun j =>
      let rl := b + g * j
      (kl, kh, rl, min (min (min (rl + g) kh) (b + H)) 1)

/-- The strip certificate for strip box `(ia, ia, 19)` (generic slack): every sub-box passes
for some admissible cell numbers `Mb, Mt`. -/
def StripPassesG (sl : Built → ℚ) (I : Iv) (mdl : Model) (ia : ℕ) : Prop :=
  ∀ sb ∈ stripSubs ia, ∃ Mb Mt : ℕ,
    stripSubG sl I mdl Mb Mt sb.1 sb.2.1 sb.2.2.1 sb.2.2.2 (19 / 20) = true

/-- The strip certificate for strip box `(ia, ia, 19)`. -/
def StripPasses (I : Iv) (mdl : Model) (ia : ℕ) : Prop := StripPassesG (slackI I) I mdl ia

/-! ## Small `κ` (`m1smallk.py`) -/

/-- Conditions (i)–(iii) for the sub-box `ρ_T ∈ [rl, rh]`, with `M` cells in the `T`-window
(admissible: `2 ≤ M ≤ 400`, `(M+2) u₁ ≤` window length; M1 takes the largest).
`v_min = min(Q_U(0), Q_T(0))`. -/
def smallkSubG (sl : Built → ℚ) (I : Iv) (mdl : Model) (M : ℕ) (rl rh : ℚ) : Bool :=
  let u := I.u1
  let SH := 4 * u
  let d := H - rl
  let twin : ℚ × ℚ := (rl - rh - SH, 1 - rh - SH)
  let vmin := min (mdl.QU 0) (mdl.QT 0)
  match ctxForM I mdl M (twin.2 - twin.1) with
  | none => false
  | some c =>
    let g := sl (buildTOnly c twin d)
    let need := rh + 2 * u
    decide (0 ≤ g - need) &&
    decide (0 ≤ 2 * vmin * vmin - d - I.e * u - need) &&
    decide (0 ≤ I.q1 * vmin - (2 : ℚ) ^ (I.W - 1) - 1 / 3 - rh * I.q2 - 1)

/-- The small-`κ` certificate (generic slack): each of the ten sub-boxes
`ρ_T ∈ [i/200, (i+1)/200]`, `i < 10`, passes for some admissible `M`. -/
def SmallkPassesG (sl : Built → ℚ) (I : Iv) (mdl : Model) : Prop :=
  ∀ i : ℕ, i < 10 → ∃ M : ℕ, smallkSubG sl I mdl M ((i : ℚ) / 200) (min ((i : ℚ) / 200 + 1 / 200) H) = true

/-- The small-`κ` certificate. -/
def SmallkPasses (I : Iv) (mdl : Model) : Prop := SmallkPassesG (slackI I) I mdl

end Erdos883.Mid
