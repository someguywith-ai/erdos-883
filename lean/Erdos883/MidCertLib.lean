import Erdos883.MidModel
import Erdos883.MidFast

/-!
# Mid range: certificate checkers with hints (F1)

Kernel-checkable Boolean checkers that take the certificate's choices as *hints* and their
soundness lemmas, which conclude the propositions of `MidSpec.lean`:

* `boxRowOK I mdl ia ib hs` : the 20 boxes `(ia, ib, 0..19)` (strip box skipped), box `ic` with
  hint `hs[ic] = (M, option)`, evaluated with the fast slack (`MidFast`). `boxRow_sound`.
* `stripOK I mdl ia hs` : the sub-boxes of strip box `ia` with cell numbers `hs`. `strip_sound`.
* `smallk_sound`.
* `ivCerts_of` : from rows/strips/small-κ to the three certificate statements on one interval.
-/

namespace Erdos883.Mid

open Erdos883.Asym Erdos883.Asym.Box

/-- A segment of boxes `(ia, ib, ic0 + k)`, `k < hs.length`, with hints `hs[k] = (M, option)`
(the strip box is skipped). -/
def boxSegOK (I : Iv) (mdl : Model) (ia ib ic0 : ℕ) (hs : List (ℕ × Kind × ℕ × Bool)) : Bool :=
  (List.range hs.length).all fun k =>
    decide (ib = ia ∧ ic0 + k = 19) ||
      (match hs[k]? with
        | some h => decide (h.1 ∈ Ms) && decide (h.2 ∈ options) &&
            boxCheckG (fastSlackI I) I mdl ia ib (ic0 + k) h.1 h.2
        | none => false)

theorem boxSeg_sound {I : Iv} {mdl : Model} {ia ib ic0 : ℕ} {hs : List (ℕ × Kind × ℕ × Bool)}
    (h : boxSegOK I mdl ia ib ic0 hs = true) :
    ∀ ic, ic0 ≤ ic → ic < ic0 + hs.length → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  intro ic hic1 hic2 hns
  unfold boxSegOK at h
  rw [List.all_eq_true] at h
  have := h (ic - ic0) (List.mem_range.2 (by omega))
  rw [show ic0 + (ic - ic0) = ic by omega] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd (show StripBox ia ib ic from ⟨h1.1, h1.2⟩) hns
  · split at h1
    · rename_i hh _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨hh.1, h1.1.1, hh.2, h1.1.2, boxCheck_of_fast h1.2⟩
    · exact absurd h1 (by simp)

/-- A row from four segments of five boxes. -/
theorem boxRow_of_segs {I : Iv} {mdl : Model} {ia ib : ℕ}
    (h0 : ∀ ic, 0 ≤ ic → ic < 0 + 5 → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic)
    (h1 : ∀ ic, 5 ≤ ic → ic < 5 + 5 → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic)
    (h2 : ∀ ic, 10 ≤ ic → ic < 10 + 5 → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic)
    (h3 : ∀ ic, 15 ≤ ic → ic < 15 + 5 → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic) :
    ∀ ic, ic ≤ 19 → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  intro ic hic hns
  rcases (show ic < 5 ∨ (5 ≤ ic ∧ ic < 10) ∨ (10 ≤ ic ∧ ic < 15) ∨ 15 ≤ ic by omega) with
    h | h | h | h
  · exact h0 ic (by omega) h hns
  · exact h1 ic h.1 h.2 hns
  · exact h2 ic h.1 h.2 hns
  · exact h3 ic h (by omega) hns

/-- The strip box `ia` with cell numbers `hs = [(Mb, Mt), …]` for its sub-boxes (in the order of
`stripSubs`). -/
def stripOK (I : Iv) (mdl : Model) (ia : ℕ) (hs : List (ℕ × ℕ)) : Bool :=
  decide (hs.length = (stripSubs ia).length) &&
    ((stripSubs ia).zip hs).all fun p =>
      stripSubG (fastSlackI I) I mdl p.2.1 p.2.2 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 (19 / 20)

theorem strip_sound {I : Iv} {mdl : Model} {ia : ℕ} {hs : List (ℕ × ℕ)}
    (h : stripOK I mdl ia hs = true) : StripPasses I mdl ia := by
  apply stripPasses_of_fast
  intro sb hsb
  unfold stripOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hsb
  have hi' : i < hs.length := by omega
  have hmem : ((stripSubs ia)[i], hs[i]) ∈ (stripSubs ia).zip hs := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  exact ⟨hs[i].1, hs[i].2, hall _ hmem⟩

/-- One strip sub-box (index `i` of `stripSubs ia`) with cell numbers `Mb, Mt`. -/
def stripOne (I : Iv) (mdl : Model) (ia i Mb Mt : ℕ) : Bool :=
  match (stripSubs ia)[i]? with
  | some sb => stripSubG (fastSlackI I) I mdl Mb Mt sb.1 sb.2.1 sb.2.2.1 sb.2.2.2 (19 / 20)
  | none => false

theorem strip_of_all {I : Iv} {mdl : Model} {ia L : ℕ} (hL : (stripSubs ia).length = L)
    (h : ∀ i, i < L → ∃ Mb Mt, stripOne I mdl ia i Mb Mt = true) : StripPasses I mdl ia := by
  apply stripPasses_of_fast
  intro sb hsb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hsb
  obtain ⟨Mb, Mt, hM⟩ := h i (by omega)
  unfold stripOne at hM
  rw [List.getElem?_eq_getElem hi] at hM
  exact ⟨Mb, Mt, hM⟩

/-- Box certificates of one interval from the rows of every column `ia`. -/
theorem boxCerts_of_cols {I : Iv} {mdl : Model}
    (h : ∀ ia, 1 ≤ ia → ia ≤ 39 → ∀ ib, ib ≤ ia → ib ≤ 19 →
      ∀ ic, ic ≤ 19 → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic) :
    ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic → BoxPasses I mdl ia ib ic := by
  intro ia ib ic hg hns
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  exact h ia g1 g2 ib g3 g4 ic g5 hns

end Erdos883.Mid
