import Erdos883.CnPGroup

/-!
# C(n), agent L12: m-range boxes (families A, B) and family C (Lemma D), mode P

This file extends agent L10's verified mode-P checker (Erdos883/CnPCheck.lean,
Erdos883/CnPGroup.lean) with the two box types of P2's criterion that it lacked:

* **m-range boxes** `[D0,D1] × [r0,r1] × [m0,m1]`, families A (fixed `j`, `t = m+1-j`) and
  B (fixed `t`, `j = m+1-t`): one model list (at `m1`) serves every `m ∈ [m0,m1]`;
* **family C** (Lemma D, the diagonal strip): one model list serves every `r ∈ [r0, r0+w]` at a
  single `m`, with `j = j0 + (r - r0)`, `t = t0 - (r - r0)`; it uses the **corrected pad** of
  agent L5 (UU, `j0 = 2`, `w ≥ 1`: bridge threshold `k0 - 2`, i.e. rank `b + 1`).

Design: instead of comparing sorted lists (agent L5's `Domination.lean`), every actual demand
`d` of the strategy at the actual `(m, r)` is mapped injectively (`τ`) to a position of the model
list, and the model descriptors at `τ d`, `τ d + 1` are dominated by the actual socket descriptors
(`famA_TU`, `famB_TU`, `famA_UU`, `famB_UU`, `famC_TU`, `famC_UU`: pure ℕ arithmetic on L6's
`bmTU`/`bmUU`). Family-C slots are bounded by `λ` (two socket thresholds, both orders). Model
values are grouped exactly as in `CnPGroup` (`gvalTU`/`gvalUU`, group size `G` chosen per leaf)
and goodness is the weighted Hall test `goodWm`; `good_core` transfers it along `τ`.

Main results: `leaf4_sound`, `chkT4_sound`, `BoxOK4`, `boxOK4_of_chk`, `boxOK4_split{D,R,M}`,
`statement_of_boxOK4`.
-/

namespace Erdos883
namespace CnP4

open Finset Assembly Erdos883.Cn Erdos883.CnP Erdos883.Sieve

/-! ## Descriptor domination -/

/-- Descriptor order: same kind, smaller (weaker) rank threshold. -/
def DLe (P Q : Bool × ℕ) : Prop := P.1 = Q.1 ∧ P.2 ≤ Q.2

theorem dle_mk {b : Bool} {x y : ℕ} (h : x ≤ y) : DLe (b, x) (b, y) := ⟨rfl, h⟩

theorem DLe.trans {P Q R : Bool × ℕ} (h1 : DLe P Q) (h2 : DLe Q R) : DLe P R :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The m-range demand map: identity below `c`, shift by `s` from `c` on. -/
def tauB (c s d : ℕ) : ℕ := if d < c then d else d + s

theorem tauB_inj {c s d d' : ℕ} (h : tauB c s d = tauB c s d') : d = d' := by
  unfold tauB at h; split_ifs at h <;> omega

theorem tauB_lt {c s d M : ℕ} (h : d + s < M) : tauB c s d < M := by
  unfold tauB; split_ifs <;> omega

theorem bmTU_zero {NT r1 k0 j t X : ℕ} (ht : 0 < t) : bmTU NT r1 k0 j t X 0 = (true, X) := by
  simp [bmTU, ht]
theorem bmTU_blk {NT r1 k0 j t X i : ℕ} (hi : i < t) (hi0 : i ≠ 0) :
    bmTU NT r1 k0 j t X i = (true, NT - r1 - t + ilIdx (t - 1) (i - 1)) := by
  simp [bmTU, hi, hi0]
theorem bmTU_br {NT r1 k0 j t X i : ℕ} (hi : t ≤ i) :
    bmTU NT r1 k0 j t X i = (false, k0 - j + ilIdx j (j - 1 - (i - t))) := by
  simp [bmTU, show ¬ i < t by omega]
theorem bmTU_monoX {NT NT' r1 k0 j t X X' i : ℕ} (hNT : NT ≤ NT') (hX : X ≤ X') :
    DLe (bmTU NT r1 k0 j t X i) (bmTU NT' r1 k0 j t X' i) := by
  unfold bmTU DLe; split_ifs <;> simp <;> omega

theorem bmUU_zero {NT r1 k0 j t Y : ℕ} : bmUU NT r1 k0 j t Y 0 = (false, Y) := by simp [bmUU]
theorem bmUU_blk {NT r1 k0 j t Y i : ℕ} (hi0 : i ≠ 0) (hi : i ≤ t) :
    bmUU NT r1 k0 j t Y i = (true, NT - r1 - t + ilIdx t (i - 1)) := by
  simp [bmUU, hi, hi0]
theorem bmUU_br {NT r1 k0 j t Y i : ℕ} (hi : t < i) :
    bmUU NT r1 k0 j t Y i = (false, xsM k0 j (ilIdx (j - 1) (j - 2 - (i - 1 - t)))) := by
  simp [bmUU, show i ≠ 0 by omega, show ¬ i ≤ t by omega]
theorem bmUU_monoX {NT NT' r1 k0 j t Y Y' i : ℕ} (hNT : NT ≤ NT') (hY : Y ≤ Y') :
    DLe (bmUU NT r1 k0 j t Y i) (bmUU NT' r1 k0 j t Y' i) := by
  unfold bmUU DLe; split_ifs <;> simp <;> omega

/-! ## m-ranges: the four domination lemmas -/

/-- Family A, shape TU (fixed `j`, actual `t ≤ t1`; requires `t ≥ 2` unless `t = t1`). -/
theorem famA_TU {NT NT' r1 k0 j t t1 X X' d : ℕ} (hNT : NT ≤ NT') (hX : X ≤ X')
    (ht : 2 ≤ t ∨ t = t1) (htt : t ≤ t1) (hr : t1 + r1 ≤ NT) (hd : d + 1 < t + j) :
    DLe (bmTU NT r1 k0 j t1 X (tauB (t - 1) (t1 - t) d)) (bmTU NT' r1 k0 j t X' d) ∧
    DLe (bmTU NT r1 k0 j t1 X (tauB (t - 1) (t1 - t) d + 1)) (bmTU NT' r1 k0 j t X' (d + 1)) ∧
    (d < t ↔ tauB (t - 1) (t1 - t) d < t1) := by
  rcases ht with ht | ht
  swap
  · subst ht
    have e : tauB (t - 1) (t - t) d = d := by unfold tauB; split_ifs <;> omega
    rw [e]; exact ⟨bmTU_monoX hNT hX, bmTU_monoX hNT hX, Iff.rfl⟩
  unfold tauB
  by_cases h1 : d < t - 1
  · rw [if_pos h1]
    refine ⟨?_, ?_, by omega⟩
    · by_cases h0 : d = 0
      · subst h0; rw [bmTU_zero (by omega), bmTU_zero (by omega)]; exact dle_mk hX
      · rw [bmTU_blk (by omega) h0, bmTU_blk (by omega) h0]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmTU_blk (by omega) (by omega), bmTU_blk (by omega) (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
  · rw [if_neg h1]
    by_cases h2 : d = t - 1
    · subst h2
      refine ⟨?_, ?_, by omega⟩
      · rw [bmTU_blk (by omega) (by omega), bmTU_blk (by omega) (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
      · rw [bmTU_br (by omega), bmTU_br (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · refine ⟨?_, ?_, by omega⟩
      · rw [bmTU_br (by omega), bmTU_br (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
      · rw [bmTU_br (by omega), bmTU_br (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)

/-- Family B, shape TU (fixed `t`, actual `j ≤ j1`). -/
theorem famB_TU {NT NT' r1 k0 j j1 t X X' d : ℕ} (hNT : NT ≤ NT') (hX : X ≤ X')
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjj : j ≤ j1) (hjk : j1 ≤ k0) (hd : d + 1 < t + j) :
    DLe (bmTU NT r1 k0 j1 t X (tauB t (j1 - j) d)) (bmTU NT' r1 k0 j t X' d) ∧
    DLe (bmTU NT r1 k0 j1 t X (tauB t (j1 - j) d + 1)) (bmTU NT' r1 k0 j t X' (d + 1)) ∧
    (d < t ↔ tauB t (j1 - j) d < t) := by
  unfold tauB
  by_cases h1 : d < t
  · rw [if_pos h1]
    refine ⟨?_, ?_, by omega⟩
    · by_cases h0 : d = 0
      · subst h0; rw [bmTU_zero ht, bmTU_zero ht]; exact dle_mk hX
      · rw [bmTU_blk h1 h0, bmTU_blk h1 h0]; exact dle_mk (by omega)
    · by_cases h2 : d + 1 < t
      · rw [bmTU_blk h2 (by omega), bmTU_blk h2 (by omega)]; exact dle_mk (by omega)
      · rw [bmTU_br (by omega), bmTU_br (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
  · rw [if_neg h1]
    refine ⟨?_, ?_, by omega⟩
    · rw [bmTU_br (by omega), bmTU_br (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmTU_br (by omega), bmTU_br (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)

/-- Family A, shape UU (fixed `j`, actual `t ≤ t1`; requires `t ≥ 1` unless `t = t1`). -/
theorem famA_UU {NT NT' r1 k0 j t t1 Y Y' d : ℕ} (hNT : NT ≤ NT') (hY : Y ≤ Y')
    (ht : 1 ≤ t ∨ t = t1) (htt : t ≤ t1) (hr : t1 + r1 ≤ NT) (hd : d + 1 < t + j) :
    DLe (bmUU NT r1 k0 j t1 Y (tauB t (t1 - t) d)) (bmUU NT' r1 k0 j t Y' d) ∧
    DLe (bmUU NT r1 k0 j t1 Y (tauB t (t1 - t) d + 1)) (bmUU NT' r1 k0 j t Y' (d + 1)) ∧
    (d < uuE t ↔ tauB t (t1 - t) d < uuE t1) := by
  rcases ht with ht | ht
  swap
  · subst ht
    have e : tauB t (t - t) d = d := by unfold tauB; split_ifs <;> omega
    rw [e]; exact ⟨bmUU_monoX hNT hY, bmUU_monoX hNT hY, Iff.rfl⟩
  have u1 : uuE t = t + 1 := by unfold uuE; rw [if_neg (by omega)]
  have u2 : uuE t1 = t1 + 1 := by unfold uuE; rw [if_neg (by omega)]
  rw [u1, u2]
  unfold tauB
  by_cases h1 : d < t
  · rw [if_pos h1]
    refine ⟨?_, ?_, by omega⟩
    · by_cases h0 : d = 0
      · subst h0; rw [bmUU_zero, bmUU_zero]; exact dle_mk hY
      · rw [bmUU_blk h0 (by omega), bmUU_blk h0 (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmUU_blk (by omega) (by omega), bmUU_blk (by omega) (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
  · rw [if_neg h1]
    by_cases h2 : d = t
    · subst h2
      refine ⟨?_, ?_, by omega⟩
      · rw [bmUU_blk (by omega) (by omega), bmUU_blk (by omega) (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
      · rw [bmUU_br (by omega), bmUU_br (by omega)]
        exact dle_mk (by rw [show d + (t1 - d) + 1 - 1 - t1 = d + 1 - 1 - d by omega])
    · refine ⟨?_, ?_, by omega⟩
      · rw [bmUU_br (by omega), bmUU_br (by omega)]
        exact dle_mk (by rw [show d + (t1 - t) - 1 - t1 = d - 1 - t by omega])
      · rw [bmUU_br (by omega), bmUU_br (by omega)]
        exact dle_mk (by rw [show d + (t1 - t) + 1 - 1 - t1 = d + 1 - 1 - t by omega])

/-- Family B, shape UU / UU0 (fixed `t`, actual `j ≤ j1`). -/
theorem famB_UU {NT NT' r1 k0 j j1 t Y Y' d : ℕ} (hNT : NT ≤ NT') (hY : Y ≤ Y')
    (hj : 2 ≤ j) (hjj : j ≤ j1) (hjk : j1 ≤ k0) (hd : d + 1 < t + j) :
    DLe (bmUU NT r1 k0 j1 t Y (tauB (t + 1) (j1 - j) d)) (bmUU NT' r1 k0 j t Y' d) ∧
    DLe (bmUU NT r1 k0 j1 t Y (tauB (t + 1) (j1 - j) d + 1)) (bmUU NT' r1 k0 j t Y' (d + 1)) ∧
    (d < uuE t ↔ tauB (t + 1) (j1 - j) d < uuE t) := by
  unfold tauB
  by_cases h1 : d < t + 1
  · rw [if_pos h1]
    refine ⟨?_, ?_, Iff.rfl⟩
    · by_cases h0 : d = 0
      · subst h0; rw [bmUU_zero, bmUU_zero]; exact dle_mk hY
      · rw [bmUU_blk h0 (by omega), bmUU_blk h0 (by omega)]; exact dle_mk (by omega)
    · by_cases h2 : d + 1 ≤ t
      · rw [bmUU_blk (by omega) h2, bmUU_blk (by omega) h2]; exact dle_mk (by omega)
      · rw [bmUU_br (by omega), bmUU_br (by omega)]
        exact dle_mk (by unfold xsM ilIdx; split_ifs <;> omega)
  · rw [if_neg h1]
    have hu : ∀ e, t + 1 ≤ e → ¬ e < uuE t := by intro e he; unfold uuE; split_ifs <;> omega
    refine ⟨?_, ?_, ⟨fun h => absurd h (hu d (by omega)), fun h => absurd h (hu _ (by omega))⟩⟩
    · rw [bmUU_br (by omega), bmUU_br (by omega)]
      exact dle_mk (by unfold xsM ilIdx; split_ifs <;> omega)
    · rw [bmUU_br (by omega), bmUU_br (by omega)]
      exact dle_mk (by unfold xsM ilIdx; split_ifs <;> omega)

/-! ## Family C (Lemma D): the diagonal strip -/

/-- `P, Q` bound the two sockets of a demand, in one order or the other. -/
def SlotOK (P Q x y : Bool × ℕ) : Prop := (DLe P x ∧ DLe Q y) ∨ (DLe Q x ∧ DLe P y)

/-- Demand map for family C, shape TU (actual `δ = r - r0`; model: block chain of length
`t0 - w` (free part `L = t0 - w - 1`), `j0` bridges, then `w` slots). -/
def tauCT (t0 j0 w δ d : ℕ) : ℕ :=
  if d < t0 - w - 1 then d
  else if d + 1 < t0 - δ then (t0 - w + j0 - 1) + (d - (t0 - w - 1))
  else if d + 1 = t0 - δ then t0 - w - 1
  else if d - (t0 - δ) < δ then (t0 - w + j0 - 1) + (w - δ) + (d - (t0 - δ))
  else (t0 - w) + (d - (t0 - δ) - δ)

theorem tauCT_lt {t0 j0 w δ d : ℕ} (hδ : δ ≤ w) (hw : w + 2 ≤ t0) (hj : 1 ≤ j0)
    (hd : d + 1 < t0 + j0) : tauCT t0 j0 w δ d < t0 + j0 - 1 := by
  unfold tauCT; split_ifs <;> omega

theorem tauCT_inj {t0 j0 w δ d d' : ℕ} (hδ : δ ≤ w) (hw : w + 2 ≤ t0) (hj : 1 ≤ j0)
    (hd : d + 1 < t0 + j0) (hd' : d' + 1 < t0 + j0) (h : tauCT t0 j0 w δ d = tauCT t0 j0 w δ d') :
    d = d' := by
  unfold tauCT at h; split_ifs at h <;> omega

theorem famC_TU {NT NT' r0 k0 j0 t0 w δ X X' d : ℕ} (hNT : NT ≤ NT') (hX : X ≤ X')
    (hδ : δ ≤ w) (hw : w + 2 ≤ t0) (hj : 1 ≤ j0) (hjk : j0 ≤ k0) (hr : t0 + r0 ≤ NT)
    (hd : d + 1 < t0 + j0) :
    (tauCT t0 j0 w δ d < t0 - w + j0 - 1 →
      DLe (bmTU NT (r0 + w) k0 j0 (t0 - w) X (tauCT t0 j0 w δ d))
          (bmTU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) X' d) ∧
      DLe (bmTU NT (r0 + w) k0 j0 (t0 - w) X (tauCT t0 j0 w δ d + 1))
          (bmTU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) X' (d + 1)) ∧
      (d < t0 - δ ↔ tauCT t0 j0 w δ d < t0 - w)) ∧
    (t0 - w + j0 - 1 ≤ tauCT t0 j0 w δ d →
      (d < t0 - δ ∧ SlotOK (true, NT - r0 - t0 + (t0 - w - 1 - 1) / 2)
          (true, NT - r0 - t0 + (t0 - w - 1 + 1) / 2)
          (bmTU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) X' d)
          (bmTU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) X' (d + 1))) ∨
      (¬ d < t0 - δ ∧ SlotOK (false, k0 - j0 + (j0 - 1) / 2) (false, k0 - j0 + (j0 + 1) / 2)
          (bmTU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) X' d)
          (bmTU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) X' (d + 1)))) := by
  by_cases c1 : d < t0 - w - 1
  · have he : tauCT t0 j0 w δ d = d := by unfold tauCT; rw [if_pos c1]
    rw [he]
    refine ⟨fun _ => ⟨?_, ?_, by omega⟩, fun h => by omega⟩
    · by_cases h0 : d = 0
      · subst h0; rw [bmTU_zero (by omega), bmTU_zero (by omega)]; exact dle_mk hX
      · rw [bmTU_blk (by omega) h0, bmTU_blk (by omega) h0]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmTU_blk (by omega) (by omega), bmTU_blk (by omega) (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
  by_cases c2 : d + 1 < t0 - δ
  · have he : tauCT t0 j0 w δ d = (t0 - w + j0 - 1) + (d - (t0 - w - 1)) := by
      unfold tauCT; rw [if_neg c1, if_pos c2]
    rw [he]
    refine ⟨fun h => by omega, fun _ => Or.inl ⟨by omega, ?_⟩⟩
    rw [bmTU_blk (by omega) (by omega), bmTU_blk (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one d with hp | hp
    · left; exact ⟨dle_mk (by unfold ilIdx; split_ifs <;> omega),
        dle_mk (by unfold ilIdx; split_ifs <;> omega)⟩
    · right; exact ⟨dle_mk (by unfold ilIdx; split_ifs <;> omega),
        dle_mk (by unfold ilIdx; split_ifs <;> omega)⟩
  by_cases c3 : d + 1 = t0 - δ
  · have he : tauCT t0 j0 w δ d = t0 - w - 1 := by
      unfold tauCT; rw [if_neg c1, if_neg c2, if_pos c3]
    rw [he]
    refine ⟨fun _ => ⟨?_, ?_, by omega⟩, fun h => by omega⟩
    · rw [bmTU_blk (by omega) (by omega), bmTU_blk (by omega) (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmTU_br (by omega), bmTU_br (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
  by_cases c4 : d - (t0 - δ) < δ
  · have he : tauCT t0 j0 w δ d = (t0 - w + j0 - 1) + (w - δ) + (d - (t0 - δ)) := by
      unfold tauCT; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
    rw [he]
    refine ⟨fun h => by omega, fun _ => Or.inr ⟨by omega, ?_⟩⟩
    rw [bmTU_br (by omega), bmTU_br (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (j0 + δ - 1 - (d - (t0 - δ))) with hp | hp <;>
    first
      | (left; constructor <;> (apply dle_mk; unfold ilIdx; split_ifs <;> omega))
      | (right; constructor <;> (apply dle_mk; unfold ilIdx; split_ifs <;> omega))
  · have he : tauCT t0 j0 w δ d = (t0 - w) + (d - (t0 - δ) - δ) := by
      unfold tauCT; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
    rw [he]
    refine ⟨fun _ => ⟨?_, ?_, by omega⟩, fun h => by omega⟩
    · rw [bmTU_br (by omega), bmTU_br (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmTU_br (by omega), bmTU_br (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)

/-- Demand map for family C, shape UU (model block of length `t0 - w`, `j0 - 1` bridges). -/
def tauCU (t0 j0 w δ d : ℕ) : ℕ :=
  if d < t0 - w then d
  else if d < t0 - δ then (t0 - w + j0 - 1) + (d - (t0 - w))
  else if d = t0 - δ then t0 - w
  else if d - (t0 - δ) - 1 < δ then (t0 - w + j0 - 1) + (w - δ) + (d - (t0 - δ) - 1)
  else (t0 - w) + 1 + (d - (t0 - δ) - 1 - δ)

theorem tauCU_lt {t0 j0 w δ d : ℕ} (hδ : δ ≤ w) (hw : w + 1 ≤ t0) (hj : 2 ≤ j0)
    (hd : d + 1 < t0 + j0) : tauCU t0 j0 w δ d < t0 + j0 - 1 := by
  unfold tauCU; split_ifs <;> omega

theorem tauCU_inj {t0 j0 w δ d d' : ℕ} (hδ : δ ≤ w) (hw : w + 1 ≤ t0) (hj : 2 ≤ j0)
    (hd : d + 1 < t0 + j0) (hd' : d' + 1 < t0 + j0) (h : tauCU t0 j0 w δ d = tauCU t0 j0 w δ d') :
    d = d' := by
  unfold tauCU at h; split_ifs at h <;> omega

/-- Model `u*` threshold for family C, UU: the **corrected pad** (agent L5) for `j0 = 2`, `w ≥ 1`
uses `k0 - 1` (rank `b + 1`) instead of `k0`. -/
def kBC (k0 j0 w : ℕ) : ℕ := if j0 = 2 ∧ 0 < w then k0 - 1 else k0

set_option maxHeartbeats 2000000 in
theorem famC_UU {NT NT' r0 k0 j0 t0 w δ Y Y' d : ℕ} (hNT : NT ≤ NT') (hY : Y ≤ Y')
    (hδ : δ ≤ w) (hw : w + 1 ≤ t0) (hj : 2 ≤ j0) (hjk : j0 ≤ k0) (hr : t0 + r0 ≤ NT)
    (hd : d + 1 < t0 + j0) :
    (tauCU t0 j0 w δ d < t0 - w + j0 - 1 →
      DLe (bmUU NT (r0 + w) (kBC k0 j0 w) j0 (t0 - w) Y (tauCU t0 j0 w δ d))
          (bmUU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) Y' d) ∧
      DLe (bmUU NT (r0 + w) (kBC k0 j0 w) j0 (t0 - w) Y (tauCU t0 j0 w δ d + 1))
          (bmUU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) Y' (d + 1)) ∧
      (d < uuE (t0 - δ) ↔ tauCU t0 j0 w δ d < uuE (t0 - w))) ∧
    (t0 - w + j0 - 1 ≤ tauCU t0 j0 w δ d →
      (d < uuE (t0 - δ) ∧ SlotOK (true, NT - r0 - t0 + (t0 - w - 1) / 2)
          (true, NT - r0 - t0 + (t0 - w + 1) / 2)
          (bmUU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) Y' d)
          (bmUU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) Y' (d + 1))) ∨
      (¬ d < uuE (t0 - δ) ∧ SlotOK (false, k0 - j0 + (j0 - 2) / 2) (false, k0 - j0 + j0 / 2)
          (bmUU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) Y' d)
          (bmUU NT' (r0 + δ) (k0 + δ) (j0 + δ) (t0 - δ) Y' (d + 1)))) := by
  have u1 : uuE (t0 - δ) = t0 - δ + 1 := by unfold uuE; rw [if_neg (by omega)]
  have u2 : uuE (t0 - w) = t0 - w + 1 := by unfold uuE; rw [if_neg (by omega)]
  rw [u1, u2]
  by_cases c1 : d < t0 - w
  · have he : tauCU t0 j0 w δ d = d := by unfold tauCU; rw [if_pos c1]
    rw [he]
    refine ⟨fun _ => ⟨?_, ?_, by omega⟩, fun h => by omega⟩
    · by_cases h0 : d = 0
      · subst h0; rw [bmUU_zero, bmUU_zero]; exact dle_mk hY
      · rw [bmUU_blk h0 (by omega), bmUU_blk h0 (by omega)]
        exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmUU_blk (by omega) (by omega), bmUU_blk (by omega) (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
  by_cases c2 : d < t0 - δ
  · have he : tauCU t0 j0 w δ d = (t0 - w + j0 - 1) + (d - (t0 - w)) := by
      unfold tauCU; rw [if_neg c1, if_pos c2]
    rw [he]
    refine ⟨fun h => by omega, fun _ => Or.inl ⟨by omega, ?_⟩⟩
    rw [bmUU_blk (by omega) (by omega), bmUU_blk (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one d with hp | hp
    · left; exact ⟨dle_mk (by unfold ilIdx; split_ifs <;> omega),
        dle_mk (by unfold ilIdx; split_ifs <;> omega)⟩
    · right; exact ⟨dle_mk (by unfold ilIdx; split_ifs <;> omega),
        dle_mk (by unfold ilIdx; split_ifs <;> omega)⟩
  by_cases c3 : d = t0 - δ
  · have he : tauCU t0 j0 w δ d = t0 - w := by
      unfold tauCU; rw [if_neg c1, if_neg c2, if_pos c3]
    rw [he]
    refine ⟨fun _ => ⟨?_, ?_, by omega⟩, fun h => by omega⟩
    · rw [bmUU_blk (by omega) (by omega), bmUU_blk (by omega) (by omega)]
      exact dle_mk (by unfold ilIdx; split_ifs <;> omega)
    · rw [bmUU_br (by omega), bmUU_br (by omega)]
      exact dle_mk (by unfold kBC xsM ilIdx; split_ifs <;> omega)
  by_cases c4 : d - (t0 - δ) - 1 < δ
  · have he : tauCU t0 j0 w δ d = (t0 - w + j0 - 1) + (w - δ) + (d - (t0 - δ) - 1) := by
      unfold tauCU; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
    rw [he]
    refine ⟨fun h => by omega, fun _ => Or.inr ⟨by omega, ?_⟩⟩
    rw [bmUU_br (by omega), bmUU_br (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (j0 + δ - 2 - (d - 1 - (t0 - δ))) with hp | hp <;>
    first
      | (left; constructor <;> (apply dle_mk; unfold xsM ilIdx; split_ifs <;> omega))
      | (right; constructor <;> (apply dle_mk; unfold xsM ilIdx; split_ifs <;> omega))
  · have he : tauCU t0 j0 w δ d = (t0 - w) + 1 + (d - (t0 - δ) - 1 - δ) := by
      unfold tauCU; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
    rw [he]
    have hk : kBC k0 j0 w = k0 := by unfold kBC; rw [if_neg (by omega)]
    rw [hk]
    refine ⟨fun _ => ⟨?_, ?_, by omega⟩, fun h => by omega⟩
    · rw [bmUU_br (by omega), bmUU_br (by omega)]
      exact dle_mk (by unfold xsM ilIdx; split_ifs <;> omega)
    · rw [bmUU_br (by omega), bmUU_br (by omega)]
      exact dle_mk (by unfold xsM ilIdx; split_ifs <;> omega)

/-! ## Goodness transfer along an injective demand map -/

/-- **Core transfer.** Model groups `gs` (contiguous on `[0, M)`, weighted Hall test `goodWm`),
an injective map `τ` of the `m` actual demands into `[0, M)`, and every group containing `τ d`
has value `≤ lam d`: then `lam` is good. -/
theorem good_core {m M : ℕ} {lam : ℕ → ℕ} (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true)
    (hg : goodWm M gs = true) (hmM : m ≤ M) (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M)
    (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 → g.2.2 ≤ lam d) : GoodList m lam := by
  classical
  intro v
  by_cases hv : m ≤ v
  · exact (card_le_card (filter_subset _ _)).trans ((card_range m).le.trans hv)
  have hsub : ((range m).filter fun d => lam d ≤ v).image τ ⊆
      (gs.filter fun g => decide (g.2.2 ≤ v)).foldr (fun g acc => Icc g.1 g.2.1 ∪ acc) ∅ := by
    intro e he
    rw [mem_image] at he
    obtain ⟨d, hd, rfl⟩ := he
    rw [mem_filter, mem_range] at hd
    obtain ⟨g, hgm, h1, h2⟩ := contig_cover gs 0 M hc (τ d) (Nat.zero_le _) (hτ d hd.1)
    exact mem_foldr (List.mem_filter.2 ⟨hgm, by simpa using (hval d hd.1 g hgm h1 h2).trans hd.2⟩)
      h1 h2
  have hinj' : Set.InjOn τ (((range m).filter fun d => lam d ≤ v : Finset ℕ) : Set ℕ) := by
    intro d hd d' hd' h
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hd hd'
    exact hinj d hd.1 d' hd'.1 h
  rw [← card_image_of_injOn hinj']
  refine (card_le_card hsub).trans ((card_foldr_le _).trans ?_)
  have h1 : ((gs.filter fun g => decide (g.2.2 ≤ v)).map fun g => g.2.1 + 1 - g.1).sum =
      cntLe gs v := rfl
  rw [h1, cntLe_filter_lt gs (show v < M by omega)]
  exact cntLe_le _ hg v

/-! ## One demand from two dominated sockets -/

theorem entry_le {nH nE n : ℕ} {uL tL uL' tL' : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnE : nE ≤ n) (hsu : uL'.Sublist uL) (hst : tL'.Sublist tL)
    {A : Finset ℕ} {b : ℕ → ℕ} {tE : ℕ} {blk : Finset ℕ} {D1 pen d : ℕ} (hD : Dd n A ≤ D1)
    (hpen : Rr n A + blk.card ≤ pen) {P Q x y : Bool × ℕ} (hP : DLe P x) (hQ : DLe Q y)
    (h0 : RelD uL' tL' (b d) x) (h1 : RelD uL' tL' (b (d + 1)) y) :
    entryP nE W2 QU QT D1 pen (decide (d < tE)) P Q ≤ (demand A b tE blk d).card := by
  have r0 := relD_mono hsu hst hP.1 hP.2 h0
  have r1 := relD_mono hsu hst hQ.1 hQ.2 h1
  have key := modelP_le hd.hv hd.hR hd.hW2 hnE b (fun i => if i = d then P else Q) tE blk hD hpen d
    (by simpa using r0) (by simpa [show d + 1 ≠ d by omega] using r1)
  rw [modelP_eq_entry] at key
  simpa [show d + 1 ≠ d by omega] using key

/-- A value `v` bounds demand `d` (with actual socket descriptors `bmA`). -/
def Bnd (nE W2 QU QT D1 pen tE : ℕ) (bmA : ℕ → Bool × ℕ) (d v : ℕ) : Prop :=
  v = 0 ∨ ∃ P Q, v ≤ entryP nE W2 QU QT D1 pen (decide (d < tE)) P Q ∧ DLe P (bmA d) ∧
    DLe Q (bmA (d + 1))

theorem bnd_gvalTU {nE W2 QU QT D1 pen NT r1 k0 j t X tE : ℕ} {bmA : ℕ → Bool × ℕ}
    {g : ℕ × ℕ} {e d : ℕ} (h1 : g.1 ≤ e) (h2 : e ≤ g.2)
    (hdom0 : DLe (bmTU NT r1 k0 j t X e) (bmA d))
    (hdom1 : DLe (bmTU NT r1 k0 j t X (e + 1)) (bmA (d + 1))) (hk : d < tE ↔ e < t) :
    Bnd nE W2 QU QT D1 pen tE bmA d (gvalTU nE W2 QU QT D1 pen NT r1 k0 j t X g) := by
  unfold gvalTU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg
    obtain ⟨⟨hra, hrb⟩, hkind⟩ := hreg
    have ea := envTU_le (NT := NT) (r1 := r1) (k0 := k0) (X := X) hra h1 h2
    have eb := envTU_le (NT := NT) (r1 := r1) (k0 := k0) (X := X) hrb
      (by omega : g.1 + 1 ≤ e + 1) (by omega : e + 1 ≤ g.2 + 1)
    have hkk : decide (g.1 < t) = decide (d < tE) := by
      by_cases hdt : d < tE
      · have := hk.1 hdt; simp only [hdt, decide_true, decide_eq_true_eq]; omega
      · have := mt hk.2 hdt; simp only [hdt, decide_false, decide_eq_false_iff_not]; omega
    right
    rw [hkk]
    exact ⟨_, _, le_rfl, DLe.trans ea hdom0, DLe.trans eb hdom1⟩
  · left; rfl

theorem bnd_gvalUU {nE W2 QU QT D1 pen NT r1 k0 j t Y tE : ℕ} {bmA : ℕ → Bool × ℕ}
    {g : ℕ × ℕ} {e d : ℕ} (h1 : g.1 ≤ e) (h2 : e ≤ g.2)
    (hdom0 : DLe (bmUU NT r1 k0 j t Y e) (bmA d))
    (hdom1 : DLe (bmUU NT r1 k0 j t Y (e + 1)) (bmA (d + 1))) (hk : d < tE ↔ e < uuE t) :
    Bnd nE W2 QU QT D1 pen tE bmA d (gvalUU nE W2 QU QT D1 pen NT r1 k0 j t Y g) := by
  unfold gvalUU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg
    obtain ⟨⟨hra, hrb⟩, hkind⟩ := hreg
    have ea := envUU_le (NT := NT) (r1 := r1) (Y := Y) hra h1 h2
    have eb := envUU_le (NT := NT) (r1 := r1) (Y := Y) hrb
      (by omega : g.1 + 1 ≤ e + 1) (by omega : e + 1 ≤ g.2 + 1)
    have hkk : decide (g.1 < uuE t) = decide (d < tE) := by
      by_cases hdt : d < tE
      · have := hk.1 hdt; simp only [hdt, decide_true, decide_eq_true_eq]; omega
      · have := mt hk.2 hdt; simp only [hdt, decide_false, decide_eq_false_iff_not]; omega
    right
    rw [hkk]
    exact ⟨_, _, le_rfl, DLe.trans ea hdom0, DLe.trans eb hdom1⟩
  · left; rfl

theorem gvalTU_zero {nE W2 QU QT D1 pen NT r1 k0 j t X : ℕ} {g : ℕ × ℕ} (h : t + j ≤ g.2 + 1) :
    gvalTU nE W2 QU QT D1 pen NT r1 k0 j t X g = 0 := by
  unfold gvalTU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, regTU, decide_eq_true_eq] at hreg
    omega
  · rfl

theorem gvalUU_zero {nE W2 QU QT D1 pen NT r1 k0 j t Y : ℕ} {g : ℕ × ℕ} (hj : 1 ≤ j)
    (h : t + j ≤ g.2 + 1) : gvalUU nE W2 QU QT D1 pen NT r1 k0 j t Y g = 0 := by
  unfold gvalUU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, regUU, decide_eq_true_eq] at hreg
    omega
  · rfl

/-- Family-C slot value: both block-extra orders and both link-extra orders. -/
def lamC (nE W2 QU QT D1 pen : ℕ) (P Q P' Q' : Bool × ℕ) : ℕ :=
  min (min (entryP nE W2 QU QT D1 pen true P Q) (entryP nE W2 QU QT D1 pen true Q P))
    (min (entryP nE W2 QU QT D1 pen false P' Q') (entryP nE W2 QU QT D1 pen false Q' P'))

theorem bnd_lamC {nE W2 QU QT D1 pen tE : ℕ} {bmA : ℕ → Bool × ℕ} {d : ℕ}
    {P Q P' Q' : Bool × ℕ}
    (h : (d < tE ∧ SlotOK P Q (bmA d) (bmA (d + 1))) ∨
      (¬ d < tE ∧ SlotOK P' Q' (bmA d) (bmA (d + 1)))) :
    Bnd nE W2 QU QT D1 pen tE bmA d (lamC nE W2 QU QT D1 pen P Q P' Q') := by
  right
  unfold lamC
  rcases h with ⟨hd, h | h⟩ | ⟨hd, h | h⟩
  · refine ⟨P, Q, ?_, h.1, h.2⟩; simp only [hd, decide_true]; omega
  · refine ⟨Q, P, ?_, h.1, h.2⟩; simp only [hd, decide_true]; omega
  · refine ⟨P', Q', ?_, h.1, h.2⟩; simp only [hd, decide_false]; omega
  · refine ⟨Q', P', ?_, h.1, h.2⟩; simp only [hd, decide_false]; omega

/-! ## From model groups to `Supplies` -/

theorem good_generic {nH nE n m M : ℕ} {uL tL uL' tL' : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnE : nE ≤ n) (hsu : uL'.Sublist uL) (hst : tL'.Sublist tL)
    {A : Finset ℕ} {b : ℕ → ℕ} {tE : ℕ} {blk : Finset ℕ} {D1 pen : ℕ} {bmA : ℕ → Bool × ℕ}
    (hD : Dd n A ≤ D1) (hpen : Rr n A + blk.card ≤ pen)
    (hrel : ∀ i ≤ m, RelD uL' tL' (b i) (bmA i))
    (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true) (hg : goodWm M gs = true) (hmM : m ≤ M)
    (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M) (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 →
      Bnd nE W2 QU QT D1 pen tE bmA d g.2.2) :
    HasGoodBounds m (demand A b tE blk) := by
  refine ⟨fun d => (demand A b tE blk d).card, fun _ _ => le_rfl,
    good_core gs hc hg hmM τ hτ hinj ?_⟩
  intro d hdm g hgm h1 h2
  rcases hval d hdm g hgm h1 h2 with h0 | ⟨P, Q, hv, hP, hQ⟩
  · rw [h0]; exact Nat.zero_le _
  · exact hv.trans (entry_le hd hnE hsu hst hD hpen hP hQ (hrel d (by omega)) (hrel (d + 1) hdm))

/-! ## The actual strategies -/

/-- Common data of a leaf: certificate data, the actual set `A` and the rank lists on `[1, n]`. -/
structure Ctx (nH n : ℕ) (uL tL : List ℕ) (W W2 QU QT : ℕ) (A : Finset ℕ) : Prop where
  hd : DataOK nH uL tL W W2 QU QT
  hn : n ≤ nH
  hA : A ⊆ Icc 1 n
  hcard : f n < A.card

theorem Ctx.hv' {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) :
    Valid n (uL.filter fun x => decide (x ≤ n)) (tL.filter fun x => decide (x ≤ n)) :=
  valid_filter c.hd.hv c.hn

/-- Basic counting facts in a context. -/
theorem Ctx.facts {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) :
    Dd n A + Rr n A + 1 ≤ (uL.filter fun x => decide (x ≤ n)).length ∧
      (uL.filter fun x => decide (x ≤ n)).length ≤ uL.length ∧
      Rr n A ≤ (n + 3) / 6 ∧ (n + 3) / 6 ≤ (nH + 3) / 6 := by
  have hkc := key_count c.hA c.hcard
  have hSlen := S_length c.hv' c.hA (n := n)
  have hSle := S_length_le c.hv' (A := A)
  refine ⟨by omega, List.filter_sublist.length_le, ?_, Nat.div_le_div_right (by have := c.hn; omega)⟩
  rw [← card_tts]; exact card_le_card sdiff_subset

/-- Facts on units of rank `≥ k0`: `T`-coprimality count and non-coprime units. -/
theorem Ctx.units {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) {nE k0 : ℕ} (hnE : nE ≤ n) :
    (∀ x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1),
      lt1 nE W (qv QU (k0 - 1)) ≤ ((tts n).filter fun y => Nat.Coprime x y).card) ∧
    (∀ x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1),
      ncU n x ≤ uL.length - lu1 nE W (qv QU (k0 - 1))) := by
  have hsu : (uL.filter fun x => decide (x ≤ n)).Sublist uL := List.filter_sublist
  have hlen' := hsu.length_le
  have hunit : ∀ x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1), x ≠ 0 ∧ x ≤ n ∧
      Nat.Coprime x 6 ∧ (qv QU (k0 - 1) : ℚ) / 2 ^ 32 ≤ rho5 x := by
    intro x hx
    have hxn : x ∈ uns n := (c.hv'.2.2.1 x).1 (List.mem_of_mem_drop hx)
    simp only [uns, mem_filter, mem_Icc] at hxn
    exact ⟨by omega, hxn.1.2, cop6_of hxn.2, c.hd.hR.1 _ _ ((hsu.drop _).subset hx)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
    rw [← tts_cop_eq]
    exact cntT1_ge hnE a1 a3 a4 (c.hd.hW x a1 (by have := c.hn; omega))
  · obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
    have hc1 := cntU1_ge hnE a1 a4 (c.hd.hW x a1 (by have := c.hn; omega)) (W := W)
    rw [uns_cop_eq] at hc1
    have hc2 := hc_add_cop (uns n) x
    have hc3 : ncU n x ≤ hc (uns n) x := hc_mono (erase_subset _ _) x
    have hc4 := card_uns_eq c.hv'
    omega

/-- **TU leaves**: an actual TU strategy at `(k0', R, j, t)`, plus model groups with a demand map. -/
theorem tu_case {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) {nE m M k0 k0' R j t D1 pen : ℕ} (hnE : nE ≤ n)
    (hk0 : k0 ≤ k0') (hk : k0' ≤ Dd n A + Rr n A + 1) (hR : Rr n A ≤ R) (hj : 1 ≤ j) (ht : 1 ≤ t)
    (hm : t + j = m + 1) (hjk : j ≤ k0') (htN : t + R ≤ (n + 3) / 6)
    (hXL : 1 + R ≤ lt1 nE W (qv QU (k0 - 1))) (hD : Dd n A ≤ D1) (hpen : R + t ≤ pen)
    (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true) (hg : goodWm M gs = true) (hmM : m ≤ M)
    (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M) (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 →
      Bnd nE W2 QU QT D1 pen t
        (bmTU ((n + 3) / 6) R k0' j t (lt1 nE W (qv QU (k0 - 1)) - 1 - R)) d g.2.2) :
    Supplies A m := by
  obtain ⟨hLx, -⟩ := c.units (k0 := k0) hnE
  obtain ⟨f1, f2, f3, f4⟩ := c.facts
  set L := lt1 nE W (qv QU (k0 - 1))
  have hex : ∃ x, x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1) := by
    refine ⟨((uL.filter fun x => decide (x ≤ n)).drop (k0 - 1)).headD 0, ?_⟩
    have : 0 < ((uL.filter fun x => decide (x ≤ n)).drop (k0 - 1)).length := by
      rw [List.length_drop]; omega
    cases hl : (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1) with
    | nil => rw [hl] at this; simp at this
    | cons y l => simp
  obtain ⟨x0, hx0⟩ := hex
  have hLN : L ≤ (n + 3) / 6 := by
    have := hLx x0 hx0
    rw [← card_tts]; exact this.trans (card_le_card (filter_subset _ _))
  obtain ⟨S, hSt, hrel⟩ := exists_TU c.hv' c.hA c.hcard (r1 := R) (X := L - 1 - R)
    (NCT := (n + 3) / 6 - L) (m := m) (j := j) (t := t) (k0 := k0')
    hk hR hj ht (by omega) hjk htN (by omega)
    (fun x hx => by
      have := hc_add_cop (tts n) x
      have := hLx x (mem_drop_of_le (by omega) hx)
      have := card_tts n
      omega)
  refine Or.inl ⟨S, ?_⟩
  unfold TUStrategy.demands demandTU
  rw [hSt]
  have hb := block_card_le t S.τ
  exact good_generic c.hd hnE List.filter_sublist List.filter_sublist hD (by omega) hrel gs hc hg
    hmM τ hτ hinj hval

/-- **UU / UU0 leaves**. -/
theorem uu_case {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) {nE m M k0 k0' R j t D1 pen : ℕ} (hnE : nE ≤ n)
    (hk0 : k0 ≤ k0') (hk : k0' ≤ Dd n A + Rr n A + 1) (hR : Rr n A ≤ R) (hj : 2 ≤ j)
    (hm : t + j = m + 1) (hjk : j ≤ k0') (htN : t + R ≤ (n + 3) / 6)
    (hY : 2 + (uL.length - lu1 nE W (qv QU (k0 - 1))) ≤ k0) (hD : Dd n A ≤ D1)
    (hpen : R + t ≤ pen)
    (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true) (hg : goodWm M gs = true) (hmM : m ≤ M)
    (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M) (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 →
      Bnd nE W2 QU QT D1 pen (uuE t)
        (bmUU ((n + 3) / 6) R k0' j t (k0' - 2 - (uL.length - lu1 nE W (qv QU (k0 - 1))))) d
        g.2.2) :
    Supplies A m := by
  obtain ⟨-, hNC⟩ := c.units (k0 := k0) hnE
  obtain ⟨S, hSt, hrel⟩ := exists_UU c.hv' c.hA c.hcard (r1 := R)
    (Y := k0' - 2 - (uL.length - lu1 nE W (qv QU (k0 - 1))))
    (NCU := uL.length - lu1 nE W (qv QU (k0 - 1))) (m := m) (j := j) (t := t) (k0 := k0')
    hk hR hj hm hjk htN (by omega) (fun x hx => hNC x (mem_drop_of_le (by omega) hx))
  refine Or.inr ⟨S, ?_⟩
  unfold UUStrategy.demands demandUU
  rw [hSt]
  have hb := block_card_le t S.τ
  exact good_generic c.hd hnE List.filter_sublist List.filter_sublist hD (by omega) hrel gs hc hg
    hmM τ hτ hinj hval

/-! ## Leaves -/

/-- The family-C slot group (`w` slots at positions `[M, m)`, value `lam`). -/
def slotC (M m w lam : ℕ) : List (ℕ × ℕ × ℕ) := if w = 0 then [] else [(M, m - 1, lam)]

/-- One leaf box `[m0,m1] × [D0,D1] × [r0,r1]`, for all `n ∈ [nL, nH]`.
* `kind = 0`: family A (fixed `j = p`, `t = m+1-j`), model at `m1`;
* `kind = 1`: family B (fixed `t = p`, `j = m+1-t`), model at `m1`;
* `kind = 2`: family C (single `m = m0 = m1`, `j0 = p`, `w = r1 - r0`).
`sh = 0`: shape TU, otherwise UU/UU0. `G`: group size of the model (`CnPGroup.groupsOf`). -/
def leaf4 (nL nH N W W2 QU QT : ℕ) (m0 m1 D0 D1 r0 r1 kind sh p G : ℕ) : Bool :=
  let nE := max (max nL (6 * m0)) (6 * r0 - 3)
  let NTL := (nE + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 ((nH + 3) / 6)
  let Lt := lt1 nE W (qv QU (k0 - 1))
  let NCU := N - lu1 nE W (qv QU (k0 - 1))
  if kind = 0 then
    if sh = 0 then
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ 1 ≤ p ∧ (p + 1 ≤ m0 ∨ (m0 = m1 ∧ p ≤ m0)) ∧ p ≤ k0 ∧
        m1 + 1 - p + r1' ≤ NTL ∧ 1 + r1' ≤ Lt) &&
      (let gs := (groupsOf G m1 (m1 + 1 - p)).map fun g => (g.1, g.2,
          gvalTU nE W2 QU QT D1' (r1' + (m1 + 1 - p)) NTL r1' k0 p (m1 + 1 - p) (Lt - 1 - r1') g)
       contig gs 0 m1 && goodWm m1 gs)
    else
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ 2 ≤ p ∧ (p ≤ m0 ∨ (m0 = m1 ∧ p ≤ m0 + 1)) ∧ p ≤ k0 ∧
        m1 + 1 - p + r1' ≤ NTL ∧ 2 + NCU ≤ k0) &&
      (let gs := (groupsOf G m1 (m1 + 1 - p)).map fun g => (g.1, g.2,
          gvalUU nE W2 QU QT D1' (r1' + (m1 + 1 - p)) NTL r1' k0 p (m1 + 1 - p) (k0 - 2 - NCU) g)
       contig gs 0 m1 && goodWm m1 gs)
  else if kind = 1 then
    if sh = 0 then
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ 1 ≤ p ∧ p ≤ m0 ∧ m1 + 1 - p ≤ k0 ∧ p + r1' ≤ NTL ∧
        1 + r1' ≤ Lt) &&
      (let gs := (groupsOf G m1 p).map fun g => (g.1, g.2,
          gvalTU nE W2 QU QT D1' (r1' + p) NTL r1' k0 (m1 + 1 - p) p (Lt - 1 - r1') g)
       contig gs 0 m1 && goodWm m1 gs)
    else
      decide (1 ≤ m0 ∧ m0 ≤ m1 ∧ p + 1 ≤ m0 ∧ m1 + 1 - p ≤ k0 ∧ p + r1' ≤ NTL ∧ 2 + NCU ≤ k0) &&
      (let gs := (groupsOf G m1 p).map fun g => (g.1, g.2,
          gvalUU nE W2 QU QT D1' (r1' + p) NTL r1' k0 (m1 + 1 - p) p (k0 - 2 - NCU) g)
       contig gs 0 m1 && goodWm m1 gs)
  else if kind = 2 then
    if sh = 0 then
      decide (1 ≤ m0 ∧ m0 = m1 ∧ 1 ≤ p ∧ p + (r1 - r0) + 1 ≤ m0 ∧ p ≤ k0 ∧
        m0 + 1 - p + r0 ≤ NTL ∧ 1 + r0 + (r1 - r0) ≤ Lt) &&
      (let gs := (groupsOf G (m0 - (r1 - r0)) (m0 + 1 - p - (r1 - r0))).map (fun g => (g.1, g.2,
          gvalTU nE W2 QU QT D1' (r0 + (m0 + 1 - p)) NTL (r0 + (r1 - r0)) k0 p
            (m0 + 1 - p - (r1 - r0)) (Lt - 1 - (r0 + (r1 - r0))) g)) ++
          (slotC (m0 - (r1 - r0)) m0 (r1 - r0)
            (lamC nE W2 QU QT D1' (r0 + (m0 + 1 - p))
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) - 1 - 1) / 2)
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) - 1 + 1) / 2)
              (false, k0 - p + (p - 1) / 2) (false, k0 - p + (p + 1) / 2)))
       contig gs 0 m0 && goodWm m0 gs)
    else
      decide (1 ≤ m0 ∧ m0 = m1 ∧ 2 ≤ p ∧ p + (r1 - r0) ≤ m0 ∧ p ≤ k0 ∧
        m0 + 1 - p + r0 ≤ NTL ∧ 2 + NCU ≤ k0) &&
      (let gs := (groupsOf G (m0 - (r1 - r0)) (m0 + 1 - p - (r1 - r0))).map (fun g => (g.1, g.2,
          gvalUU nE W2 QU QT D1' (r0 + (m0 + 1 - p)) NTL (r0 + (r1 - r0)) (kBC k0 p (r1 - r0)) p
            (m0 + 1 - p - (r1 - r0)) (k0 - 2 - NCU) g)) ++
          (slotC (m0 - (r1 - r0)) m0 (r1 - r0)
            (lamC nE W2 QU QT D1' (r0 + (m0 + 1 - p))
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) - 1) / 2)
              (true, NTL - r0 - (m0 + 1 - p) + (m0 + 1 - p - (r1 - r0) + 1) / 2)
              (false, k0 - p + (p - 2) / 2) (false, k0 - p + p / 2)))
       contig gs 0 m0 && goodWm m0 gs)
  else false

theorem leaf4_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) (hnL : nL ≤ n)
    {m0 m1 D0 D1 r0 r1 kind sh p G m : ℕ} (hm0 : m0 ≤ m) (hm1 : m ≤ m1) (hm6 : 6 * m ≤ n)
    (hD : D0 ≤ Dd n A ∧ Dd n A ≤ D1) (hr : r0 ≤ Rr n A ∧ Rr n A ≤ r1)
    (h : leaf4 nL nH uL.length W W2 QU QT m0 m1 D0 D1 r0 r1 kind sh p G = true) :
    Supplies A m := by
  obtain ⟨f1, f2, f3, f4⟩ := c.facts
  have hnE : max (max nL (6 * m0)) (6 * r0 - 3) ≤ n := by omega
  have hNTL : (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6 ≤ (n + 3) / 6 :=
    Nat.div_le_div_right (by omega)
  have hD' : Dd n A ≤ min D1 (uL.length - 1 - r0) := by omega
  unfold leaf4 at h
  simp only at h
  split_ifs at h with hk0 hs0 hk1 hs1 hk2 hs2
  · -- family A, TU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    refine tu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := p) (t := m + 1 - p) le_rfl (by omega) (by omega) a3 (by omega) (by omega) (by omega)
      (by omega) a7 hD' (by omega : min r1 ((nH + 3) / 6) + (m + 1 - p) ≤
        min r1 ((nH + 3) / 6) + (m1 + 1 - p)) _ hcg hgw hm1
      (tauB (m + 1 - p - 1) (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famA_TU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := p) (t := m + 1 - p)
      (t1 := m1 + 1 - p) (X := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))
        - 1 - min r1 ((nH + 3) / 6)) (X' := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W
        (qv QU (D0 + r0 + 1 - 1)) - 1 - min r1 ((nH + 3) / 6)) (d := d)
      hNTL le_rfl (by omega) (by omega) (by omega) (by omega)
    exact bnd_gvalTU h1 h2 F.1 F.2.1 F.2.2
  · -- family A, UU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    refine uu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := p) (t := m + 1 - p) le_rfl (by omega) (by omega) a3 (by omega) a5
      (by omega) a7 hD' (by omega : min r1 ((nH + 3) / 6) + (m + 1 - p) ≤
        min r1 ((nH + 3) / 6) + (m1 + 1 - p)) _ hcg hgw hm1
      (tauB (m + 1 - p) (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famA_UU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := p) (t := m + 1 - p)
      (t1 := m1 + 1 - p) (Y := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))))
      (Y' := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1)))) (d := d)
      hNTL le_rfl (by omega) (by omega) (by omega) (by omega)
    exact bnd_gvalUU h1 h2 F.1 F.2.1 F.2.2
  · -- family B, TU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    refine tu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := m + 1 - p) (t := p) le_rfl (by omega) (by omega) (by omega) a3 (by omega) (by omega)
      (by omega) a7 hD' (le_refl _) _ hcg hgw hm1 (tauB p (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famB_TU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := m + 1 - p) (j1 := m1 + 1 - p)
      (t := p) (X := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))
        - 1 - min r1 ((nH + 3) / 6)) (X' := lt1 (max (max nL (6 * m0)) (6 * r0 - 3)) W
        (qv QU (D0 + r0 + 1 - 1)) - 1 - min r1 ((nH + 3) / 6)) (d := d)
      hNTL le_rfl a3 (by omega) (by omega) a5 (by omega)
    exact bnd_gvalTU h1 h2 F.1 F.2.1 F.2.2
  · -- family B, UU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, hcg, hgw⟩ := h
    refine uu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1) (R := min r1 ((nH + 3) / 6))
      (j := m + 1 - p) (t := p) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) a6 hD' (le_refl _) _ hcg hgw hm1 (tauB (p + 1) (m1 + 1 - p - (m + 1 - p)))
      (fun d hd => tauB_lt (by omega)) (fun d _ d' _ h => tauB_inj h) ?_
    intro d hd g hg h1 h2
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at h1 h2 ⊢
    have F := famB_UU (NT := (max (max nL (6 * m0)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1) (j := m + 1 - p) (j1 := m1 + 1 - p)
      (t := p) (Y := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))))
      (Y' := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m0))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1)))) (d := d)
      hNTL le_rfl (by omega) (by omega) a4 (by omega)
    exact bnd_gvalUU h1 h2 F.1 F.2.1 F.2.2
  · -- family C, TU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    subst a2
    have hmm : m = m0 := by omega
    subst hmm
    refine tu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1 + (Rr n A - r0))
      (R := r0 + (Rr n A - r0)) (j := p + (Rr n A - r0)) (t := m + 1 - p - (Rr n A - r0))
      (pen := r0 + (m + 1 - p)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hD' (by omega) _ hcg hgw le_rfl
      (tauCT (m + 1 - p) p (r1 - r0) (Rr n A - r0))
      (fun d hd => by have := tauCT_lt (t0 := m + 1 - p) (j0 := p) (w := r1 - r0)
                        (δ := Rr n A - r0) (d := d) (by omega) (by omega) a3 (by omega); omega)
      (fun d hd d' hd' h => tauCT_inj (by omega) (by omega) a3 (by omega) (by omega) h) ?_
    intro d hd g hg h1 h2
    have F := famC_TU (NT := (max (max nL (6 * m)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r0 := r0) (k0 := D0 + r0 + 1) (j0 := p) (t0 := m + 1 - p) (w := r1 - r0)
      (δ := Rr n A - r0) (X := lt1 (max (max nL (6 * m)) (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))
        - 1 - (r0 + (r1 - r0))) (X' := lt1 (max (max nL (6 * m)) (6 * r0 - 3)) W
        (qv QU (D0 + r0 + 1 - 1)) - 1 - (r0 + (Rr n A - r0))) (d := d)
      hNTL (by omega) (by omega) (by omega) a3 a5 (by omega) (by omega)
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
      simp only at h1 h2 ⊢
      by_cases he : tauCT (m + 1 - p) p (r1 - r0) (Rr n A - r0) d < m + 1 - p - (r1 - r0) + p - 1
      · have F1 := F.1 he
        exact bnd_gvalTU h1 h2 F1.1 F1.2.1 F1.2.2
      · rw [gvalTU_zero (by omega)]; left; rfl
    · unfold slotC at hg
      split at hg
      · simp at hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp only at h1 h2 ⊢
        exact bnd_lamC (F.2 (by omega))
  · -- family C, UU
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcg, hgw⟩ := h
    subst a2
    have hmm : m = m0 := by omega
    subst hmm
    refine uu_case c hnE (k0 := D0 + r0 + 1) (k0' := D0 + r0 + 1 + (Rr n A - r0))
      (R := r0 + (Rr n A - r0)) (j := p + (Rr n A - r0)) (t := m + 1 - p - (Rr n A - r0))
      (pen := r0 + (m + 1 - p)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) a7 hD' (by omega) _ hcg hgw le_rfl
      (tauCU (m + 1 - p) p (r1 - r0) (Rr n A - r0))
      (fun d hd => by have := tauCU_lt (t0 := m + 1 - p) (j0 := p) (w := r1 - r0)
                        (δ := Rr n A - r0) (d := d) (by omega) (by omega) a3 (by omega); omega)
      (fun d hd d' hd' h => tauCU_inj (by omega) (by omega) a3 (by omega) (by omega) h) ?_
    intro d hd g hg h1 h2
    have F := famC_UU (NT := (max (max nL (6 * m)) (6 * r0 - 3) + 3) / 6) (NT' := (n + 3) / 6)
      (r0 := r0) (k0 := D0 + r0 + 1) (j0 := p) (t0 := m + 1 - p) (w := r1 - r0)
      (δ := Rr n A - r0) (Y := D0 + r0 + 1 - 2 - (uL.length - lu1 (max (max nL (6 * m))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1))))
      (Y' := D0 + r0 + 1 + (Rr n A - r0) - 2 - (uL.length - lu1 (max (max nL (6 * m))
        (6 * r0 - 3)) W (qv QU (D0 + r0 + 1 - 1)))) (d := d)
      hNTL (by omega) (by omega) (by omega) a3 a5 (by omega) (by omega)
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
      simp only at h1 h2 ⊢
      by_cases he : tauCU (m + 1 - p) p (r1 - r0) (Rr n A - r0) d < m + 1 - p - (r1 - r0) + p - 1
      · have F1 := F.1 he
        exact bnd_gvalUU h1 h2 F1.1 F1.2.1 F1.2.2
      · rw [gvalUU_zero (by omega) (by omega)]; left; rfl
    · unfold slotC at hg
      split at hg
      · simp at hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp only at h1 h2 ⊢
        exact bnd_lamC (F.2 (by omega))

/-! ## Cover trees over `(m, D, r)` boxes -/

/-- Tree check. Codes: `0` (box outside the region), `1 kind sh p G` (leaf `leaf4`),
`2 mid` (split `D`), `3 mid` (split `r`), `4 mid` (split `m`). -/
def chkT4 (nL nH N W W2 QU QT : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, _, [] => none
  | fuel + 1, m0, m1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (nH + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | kind :: sh :: p :: G :: rest' =>
        if leaf4 nL nH N W W2 QU QT m0 m1 D0 D1 r0 r1 kind sh p G then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkT4 nL nH N W W2 QU QT fuel m0 m1 D0 mid r0 r1 rest' with
        | some rest'' => chkT4 nL nH N W W2 QU QT fuel m0 m1 (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkT4 nL nH N W W2 QU QT fuel m0 m1 D0 D1 r0 mid rest' with
        | some rest'' => chkT4 nL nH N W W2 QU QT fuel m0 m1 D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else if c = 4 then
      match rest with
      | mid :: rest' =>
        match chkT4 nL nH N W W2 QU QT fuel m0 mid D0 D1 r0 r1 rest' with
        | some rest'' => chkT4 nL nH N W W2 QU QT fuel (mid + 1) m1 D0 D1 r0 r1 rest''
        | none => none
      | _ => none
    else none

theorem chkT4_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) (hnL : nL ≤ n) :
    ∀ (fuel m0 m1 D0 D1 r0 r1 : ℕ) (l rest : List ℕ),
      chkT4 nL nH uL.length W W2 QU QT fuel m0 m1 D0 D1 r0 r1 l = some rest →
      ∀ m, m0 ≤ m → m ≤ m1 → 6 * m ≤ n →
      D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m := by
  intro fuel
  induction fuel with
  | zero => intro m0 m1 D0 D1 r0 r1 l rest h; simp [chkT4] at h
  | succ fuel ih =>
    intro m0 m1 D0 D1 r0 r1 l rest h m hm0 hm1 hm6 hD0 hD1 hr0 hr1
    cases l with
    | nil => simp [chkT4] at h
    | cons cd rest0 =>
      simp only [chkT4] at h
      split_ifs at h with h0 h0' h1 h2 h3 h4
      · exfalso
        obtain ⟨f1, f2, f3, f4⟩ := c.facts
        omega
      · split at h
        · split_ifs at h with hl
          exact leaf4_sound c hnL hm0 hm1 hm6 ⟨hD0, hD1⟩ ⟨hr0, hr1⟩ hl
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Dd n A ≤ mid
            · exact ih _ _ _ _ _ _ _ _ hl m hm0 hm1 hm6 hD0 hc hr0 hr1
            · exact ih _ _ _ _ _ _ _ _ h m hm0 hm1 hm6 (by omega) hD1 hr0 hr1
          · simp at h
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Rr n A ≤ mid
            · exact ih _ _ _ _ _ _ _ _ hl m hm0 hm1 hm6 hD0 hD1 hr0 hc
            · exact ih _ _ _ _ _ _ _ _ h m hm0 hm1 hm6 hD0 hD1 (by omega) hr1
          · simp at h
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : m ≤ mid
            · exact ih _ _ _ _ _ _ _ _ hl m hm0 hc hm6 hD0 hD1 hr0 hr1
            · exact ih _ _ _ _ _ _ _ _ h m (by omega) hm1 hm6 hD0 hD1 hr0 hr1
          · simp at h
        · simp at h

/-! ## Certificates: theorem-level boxes and the statement -/

/-- Check of a subtree covering the box `[m0,m1] × [D0,D1] × [r0,r1]`. -/
def chkBox4 (nL nH : ℕ) (C : CertP) (m0 m1 D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkT4 nL nH C.uL.length C.W C.W2 C.QU C.QT (l.length + 1) m0 m1 D0 D1 r0 r1 l).isSome

/-- The box `[m0,m1] × [D0,D1] × [r0,r1]` is handled for every `n ∈ [nL, nH]`. -/
def BoxOK4 (nL nH : ℕ) (m0 m1 D0 D1 r0 r1 : ℕ) : Prop :=
  ∀ n, nL ≤ n → n ≤ nH → ∀ m, m0 ≤ m → m ≤ m1 → 6 * m ≤ n →
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
    D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m

theorem boxOK4_of_chk {nL nH : ℕ} {C : CertP} (hb : baseP nH C = true) {m0 m1 D0 D1 r0 r1 : ℕ}
    {l : List ℕ} (h : chkBox4 nL nH C m0 m1 D0 D1 r0 r1 l = true) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard h1 h2 h3 h4
  simp only [chkBox4, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkT4_sound ⟨dataOK_of_baseP hb, hnH, hA, hcard⟩ hnL _ _ _ _ _ _ _ _ _ hrest m hm0 hm1
    hm6 h1 h2 h3 h4

theorem boxOK4_splitD {nL nH m0 m1 D0 D1 r0 r1 : ℕ} (c : ℕ)
    (h1 : BoxOK4 nL nH m0 m1 D0 c r0 r1) (h2 : BoxOK4 nL nH m0 m1 (c + 1) D1 r0 r1) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : Dd n A ≤ c
  · exact h1 n hnL hnH m hm0 hm1 hm6 A hA hcard a1 hc a3 a4
  · exact h2 n hnL hnH m hm0 hm1 hm6 A hA hcard (by omega) a2 a3 a4

theorem boxOK4_splitR {nL nH m0 m1 D0 D1 r0 r1 : ℕ} (c : ℕ)
    (h1 : BoxOK4 nL nH m0 m1 D0 D1 r0 c) (h2 : BoxOK4 nL nH m0 m1 D0 D1 (c + 1) r1) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : Rr n A ≤ c
  · exact h1 n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 hc
  · exact h2 n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 (by omega) a4

theorem boxOK4_splitM {nL nH m0 m1 D0 D1 r0 r1 : ℕ} (c : ℕ)
    (h1 : BoxOK4 nL nH m0 c D0 D1 r0 r1) (h2 : BoxOK4 nL nH (c + 1) m1 D0 D1 r0 r1) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : m ≤ c
  · exact h1 n hnL hnH m hm0 hc hm6 A hA hcard a1 a2 a3 a4
  · exact h2 n hnL hnH m (by omega) hm1 hm6 A hA hcard a1 a2 a3 a4

/-- **The statement on an interval** from the full box `[1, nH/6] × [0, N] × [0, NT]`. -/
theorem statement_of_boxOK4 {nL nH : ℕ} {C : CertP} (hb : baseP nH C = true)
    (h : BoxOK4 nL nH 1 (nH / 6) 0 C.uL.length 0 ((nH + 3) / 6)) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  intro n hnL hnH A hA hcard m hm1 hm2
  obtain ⟨f1, f2, f3, f4⟩ := Ctx.facts (⟨dataOK_of_baseP hb, hnH, hA, hcard⟩ :
    Ctx nH n C.uL C.tL C.W C.W2 C.QU C.QT A)
  have hmH : m ≤ nH / 6 := le_trans hm2 (Nat.div_le_div_right hnH)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (h n hnL hnH m hm1 hmH (by omega) A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _)
      (by omega))

/-- An `m`-range version (to combine with other checkers, e.g. a single top `m`). -/
theorem statement_of_boxOK4_m {nL nH m0 m1 : ℕ} {C : CertP} (hb : baseP nH C = true)
    (h : BoxOK4 nL nH m0 m1 0 C.uL.length 0 ((nH + 3) / 6)) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, m0 ≤ m → m ≤ m1 → 6 * m ≤ n → HasCycle A (2 * m + 1) := by
  intro n hnL hnH A hA hcard m hm1 hm2 hm6
  obtain ⟨f1, f2, f3, f4⟩ := Ctx.facts (⟨dataOK_of_baseP hb, hnH, hA, hcard⟩ :
    Ctx nH n C.uL C.tL C.W C.W2 C.QU C.QT A)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (h n hnL hnH m hm1 hm2 hm6 A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))

/-- **Soundness of the whole checker** (base data + one tree): the statement on `[nL, nH]`. -/
def cnCheck4 (nL nH : ℕ) (C : CertP) (l : List ℕ) : Bool :=
  baseP nH C && chkBox4 nL nH C 1 (nH / 6) 0 C.uL.length 0 ((nH + 3) / 6) l

theorem cnCheck4_sound {nL nH : ℕ} {C : CertP} {l : List ℕ} (h : cnCheck4 nL nH C l = true) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  simp only [cnCheck4, Bool.and_eq_true] at h
  exact statement_of_boxOK4 h.1 (boxOK4_of_chk h.1 h.2)

end CnP4
end Erdos883

/-! ## Interface with chunked base data (agent L13's `CnP2.BaseOK`, same definition) -/

namespace Erdos883
namespace CnP4

open Finset Assembly Erdos883.Cn Erdos883.CnP

/-- Base data with the unit rank list only through its length (definitionally agent L13's
`CnP2.BaseOK`). -/
def BaseOK4 (nH N W W2 QU QT : ℕ) : Prop :=
  ∃ uL tL : List ℕ, uL.length = N ∧ DataOK nH uL tL W W2 QU QT

theorem baseOK4_of_baseP {nH : ℕ} {C : CertP} (h : baseP nH C = true) :
    BaseOK4 nH C.uL.length C.W C.W2 C.QU C.QT :=
  ⟨C.uL, C.tL, rfl, dataOK_of_baseP h⟩

def chkBox4N (nL nH N W W2 QU QT m0 m1 D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkT4 nL nH N W W2 QU QT (l.length + 1) m0 m1 D0 D1 r0 r1 l).isSome

theorem boxOK4_of_chkN {nL nH N W W2 QU QT : ℕ} (hb : BaseOK4 nH N W W2 QU QT)
    {m0 m1 D0 D1 r0 r1 : ℕ} {l : List ℕ} (h : chkBox4N nL nH N W W2 QU QT m0 m1 D0 D1 r0 r1 l = true) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  obtain ⟨uL, tL, hN, hd⟩ := hb
  subst hN
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard h1 h2 h3 h4
  simp only [chkBox4N, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkT4_sound ⟨hd, hnH, hA, hcard⟩ hnL _ _ _ _ _ _ _ _ _ hrest m hm0 hm1 hm6 h1 h2 h3 h4

theorem statement_of_boxOK4N {nL nH N W W2 QU QT : ℕ} (hb : BaseOK4 nH N W W2 QU QT)
    (h : BoxOK4 nL nH 1 (nH / 6) 0 N 0 ((nH + 3) / 6)) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  obtain ⟨uL, tL, hN, hd⟩ := hb
  subst hN
  intro n hnL hnH A hA hcard m hm1 hm2
  obtain ⟨f1, f2, f3, f4⟩ := Ctx.facts (⟨hd, hnH, hA, hcard⟩ : Ctx nH n uL tL W W2 QU QT A)
  have hmH : m ≤ nH / 6 := le_trans hm2 (Nat.div_le_div_right hnH)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (h n hnL hnH m hm1 hmH (by omega) A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _)
      (by omega))

end CnP4
end Erdos883
