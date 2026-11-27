import Erdos883.AsymBoxCertL

/-! # BoxCertificates infrastructure (G5), part K: the kernel checker

The per-box check that the generated certificate modules evaluate with `decide +kernel`:
`Box.buildExplicit` in the form `Mid.buildExplicit` (G3's `build_eq`) with a **binary-search**
model `mdlF` and the fast slack `Mid.fastSlack` (`O(L log L)`) against the tail reserve `K.tail`.

`mdlF K nref TU TT` uses search trees `TU`, `TT` over the cumulative tables shifted by the atoms
`aU`, `aT` of the plateau (`TU.inord = CUM2lit.map (aU + ·)`, kernel-checked per plateau) and the
global tree `TFlit` over `pre VALSlit 0` for the masses. A linear scan of the 452-entry tables costs
~45 s / 4.6 GB per box in the kernel; the trees make every model call `O(log 452)`.
Soundness (`oneOK → ` the box clause of `Box.boxCertAt`) is in `AsymBoxCertS`. -/

namespace Erdos883.AsymBoxCert

open Erdos883.Asym Erdos883.Asym.Box Erdos883.Mid

/-! ## The specification-side table model (`Box.Qm`/`Box.Fm` with literal tables) -/

/-- Quantile on a cumulative table: the first value whose cumulative mass `a + c` reaches `s`. -/
def QrT (a s d : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => d
  | p :: r => if s ≤ a + p.2 then p.1 else QrT a s d r

/-- `Box.Qm a tot` with the literal cumulative table `C = cumL tot VALS 0`. -/
def QmT (C : List (ℚ × ℚ)) (a s : ℚ) : ℚ := QrT a s (9 / 10) C

/-- `Box.Fm` on a value table `L`. -/
def FmG (L : List (ℚ × ℚ)) (a tot y : ℚ) : ℚ :=
  if y ≤ 1 / 2 then 0 else a + tot * ((L.filter (fun p => decide (p.1 < y))).map Prod.snd).sum

/-- `Box.Fm` with the literal value table. -/
def FmT (a tot y : ℚ) : ℚ := FmG VALSlit a tot y

/-- The literal-table model of a box context (equal to `AsymBoxG.mdlB c`). -/
def mdlL (c : Box.Ctx) : Model :=
  ⟨fun s => QmT CUM2lit c.aU s, fun s => QmT CUM1lit c.aT s, fun y => FmT c.aU 2 y,
    fun y => FmT c.aT 1 y⟩

/-- The box context of `Box.boxCertAt` with `M` cells. -/
def ctxOf (K : Consts) (nref : ℕ) (thr : ℚ) (M : ℕ) : Box.Ctx := ⟨K, 6 / (nref : ℚ), M, thr⟩

/-! ## The fast model -/

/-- The unit atom `aU = 6ε + cU·u` (`= (ctxOf K nref thr M).aU`). -/
def aUof (K : Consts) (nref : ℕ) : ℚ := 6 * K.eps + K.cU * (6 / (nref : ℚ))

/-- The `T` atom `aT = 6ε + cT·u`. -/
def aTof (K : Consts) (nref : ℕ) : ℚ := 6 * K.eps + K.cT * (6 / (nref : ℚ))

/-- `Box.Fm` by binary search for the mass below `y` (`TFlit`; total mass `1`). -/
def FmF (a tot y : ℚ) : ℚ := if y ≤ 1 / 2 then 0 else a + tot * (TFlit.q y).getD 1

/-- The binary-search model with the plateau trees `TU`, `TT`. -/
def mdlF (K : Consts) (nref : ℕ) (TU TT : QTree) : Model :=
  ⟨fun s => (TU.q s).getD (9 / 10), fun s => (TT.q s).getD (9 / 10),
    fun y => FmF (aUof K nref) 2 y, fun y => FmF (aTof K nref) 1 y⟩

/-- The per-plateau facts about the search trees (kernel-checked in `AsymBoxCertP{i}`). -/
def PlatOK (K : Consts) (nref : ℕ) (TU TT : QTree) : Prop :=
  TU.inord = CUM2lit.map (fun c => (aUof K nref + c.2, c.1)) ∧ adjLe TU.inord = true ∧
  TT.inord = CUM1lit.map (fun c => (aTof K nref + c.2, c.1)) ∧ adjLe TT.inord = true

/-- The cell numbers of `BoxCertificates`. -/
def MsB : List ℕ := [400, 200, 100, 50]

/-- A per-box hint `(M, kind, jj, orientation)`. -/
abbrev Hint := ℕ × Kind × ℕ × Bool

/-- One box with one hint: admissible `M` and option, the option builds, fast slack `≥ τ`. -/
def oneOK (K : Consts) (nref : ℕ) (e thr : ℚ) (TU TT : QTree) (box : ℚ × ℚ × ℚ) (h : Hint) :
    Bool :=
  decide (h.1 ∈ MsB) && decide (h.2 ∈ options) &&
    (match Mid.buildExplicit ⟨mdlF K nref TU TT, 6 / (nref : ℚ), h.1, thr * (6 / (nref : ℚ))⟩
        (boxpar box) h.2.1 h.2.2.1 h.2.2.2 with
      | none => false
      | some b => decide (K.tail ≤ fastSlack b (6 / (nref : ℚ)) e))

/-- Grid box `(ia, ib, ic)/20`. -/
def gbox (ia ib ic : ℕ) : ℚ × ℚ × ℚ := ((ia : ℚ) / 20, (ib : ℚ) / 20, (ic : ℚ) / 20)

/-- A segment of boxes `(ia, ib, ic0 + k)`, `k < hs.length`, hint `hs[k]` (strip boxes pass). -/
def segOK (K : Consts) (nref : ℕ) (e thr : ℚ) (TU TT : QTree) (ia ib ic0 : ℕ) (hs : List Hint) :
    Bool :=
  (List.range hs.length).all fun k =>
    isStrip (gbox ia ib (ic0 + k)) ||
      (match hs[k]? with
        | some h => oneOK K nref e thr TU TT (gbox ia ib (ic0 + k)) h
        | none => false)

end Erdos883.AsymBoxCert
