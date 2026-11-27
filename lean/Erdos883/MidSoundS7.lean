import Erdos883.MidSoundS6
import Erdos883.MidSoundK

/-!
# Mid-range soundness (F5), part S7: `MidStripSound`

* `stripSubG_spec` : what a passing strip sub-box check says (cell numbers admissible; the best
  TU/UU option has `G_pv ≥ 0`; if `κ_h ≥ 19/20`, the best of TU/UU0 too).
* `pick10` : the `1/200` sub-box containing a real parameter.
* `midStripSound : MidStripSound`.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

/-! ## Unpacking a strip sub-box check -/

/-- A certified TU option (partner value `x`, orientation `o`). -/
def TUok (I : Iv) (mdl : Model) (Mb Mt : ℕ) (kl kh rl rh : ℚ) : Prop :=
  ∃ x : ℚ, ∃ o : Bool, 0 ≤ x ∧ I.THR < mdl.QU kl - mdl.FT x - rh ∧
    0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩ (mdl.QU kl) x o
      (kl - 4 * I.u1 - kh, kl - 4 * I.u1) (some (rl - rh - 4 * I.u1, 1 - rh - 4 * I.u1))
      (min (kh - rl) Mid.H) 0 false) I.u1 I.e

/-- A certified UU option (`t ≥ 1`). -/
def UUok (I : Iv) (mdl : Model) (Mb Mt : ℕ) (kl kh rl rh : ℚ) : Prop :=
  ∃ y : ℚ, ∃ o : Bool, 0 ≤ y ∧ I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl) ∧
    0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩ (mdl.QU kl) y o
      (kl - 4 * I.u1 - kh, kl - 4 * I.u1) (some (rl - rh - 4 * I.u1, 1 - rh - 4 * I.u1))
      (min (kh - rl) Mid.H) 0 false) I.u1 I.e

/-- A certified UU0 option. -/
def UU0ok (I : Iv) (mdl : Model) (Mb Mt : ℕ) (kl kh rl rh : ℚ) : Prop :=
  ∃ y : ℚ, 0 ≤ y ∧ I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl) ∧
    0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩ (mdl.QU kl) y false
      (kl - 4 * I.u1 - kh, kl - 4 * I.u1) none (min (kh - rl) Mid.H) 0 true) I.u1 I.e

lemma xgrid_nonneg {x : ℚ} (hx : x ∈ Xgrid) : 0 ≤ x := by
  unfold Xgrid at hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp at hi
  obtain ⟨k, -, rfl⟩ := hi
  positivity

lemma getLast?_filter {l : List ℚ} {P : ℚ → Bool} {x : ℚ} (h : (l.filter P).getLast? = some x) :
    x ∈ l ∧ P x = true :=
  List.mem_filter.1 (List.mem_of_getLast? h)

lemma gList_mem {sl : Built → ℚ} {p : Option ℚ} {os : List Bool} {mk : ℚ → Bool → Built} {g : ℚ}
    (h : some g ∈ gList sl p os mk) : ∃ q o, p = some q ∧ o ∈ os ∧ g = sl (mk q o) := by
  cases p with
  | none => simp [gList] at h
  | some q =>
    simp only [gList, List.mem_map] at h
    obtain ⟨o, ho, he⟩ := h
    exact ⟨q, o, rfl, ho, (Option.some.inj he).symm⟩

theorem stripSubG_spec {I : Iv} {mdl : Model} {Mb Mt : ℕ} {kl kh rl rh : ℚ}
    (h : stripSubG (slackI I) I mdl Mb Mt kl kh rl rh (19 / 20) = true) :
    (2 ≤ Mb ∧ (Mb : ℚ) + 2 ≤ ((kl - 4 * I.u1) - (kl - 4 * I.u1 - kh)) * I.q1) ∧
    (2 ≤ Mt ∧ (Mt : ℚ) + 2 ≤ ((1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1)) * I.q1) ∧
    (TUok I mdl Mb Mt kl kh rl rh ∨ UUok I mdl Mb Mt kl kh rl rh) ∧
    (19 / 20 ≤ kh → TUok I mdl Mb Mt kl kh rl rh ∨ UU0ok I mdl Mb Mt kl kh rl rh) := by
  unfold stripSubG at h
  dsimp only at h
  have e : (⟨mdl, I.u1, 400, I.THR⟩ : Mid.Ctx).xy kl rh =
      (mdl.QU kl, (Xgrid.filter (fun x => decide (mdl.QU kl - mdl.FT x - rh > I.THR))).getLast?,
        (Xgrid.filter (fun y => decide (kl - mdl.FU y - 2 * (1 - mdl.QU kl) > I.THR))).getLast?) :=
    rfl
  rw [e] at h
  dsimp only at h
  generalize hx : (Xgrid.filter (fun x => decide (mdl.QU kl - mdl.FT x - rh > I.THR))).getLast? = X
    at h
  generalize hy : (Xgrid.filter (fun y => decide (kl - mdl.FU y - 2 * (1 - mdl.QU kl) > I.THR))).getLast?
    = Y at h
  split at h
  swap
  · simp at h
  rename_i cb ct hcb hct
  unfold ctxForM at hcb hct
  split_ifs at hcb with h1
  split_ifs at hct with h2
  cases hcb
  cases hct
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_le] at h
  obtain ⟨hA, hB⟩ := h
  refine ⟨⟨h1.1, h1.2.2⟩, ⟨h2.1, h2.2.2⟩, ?_, ?_⟩
  · obtain ⟨g, hg, hg0⟩ := okG_optMax hA
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨x0, o, hx0, -, rfl⟩ := gList_mem hg
      rw [hx0] at hx
      obtain ⟨hxX, hxP⟩ := getLast?_filter hx
      left
      exact ⟨x0, o, xgrid_nonneg hxX, by simpa using hxP, hg0⟩
    · obtain ⟨y0, o, hy0, -, rfl⟩ := gList_mem hg
      rw [hy0] at hy
      obtain ⟨hyX, hyP⟩ := getLast?_filter hy
      right
      exact ⟨y0, o, xgrid_nonneg hyX, by simpa using hyP, hg0⟩
  · intro hkh
    rcases hB with hB | hB
    · exact absurd hkh (not_le.2 hB)
    obtain ⟨g, hg, hg0⟩ := okG_optMax hB
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨x0, o, hx0, -, rfl⟩ := gList_mem hg
      rw [hx0] at hx
      obtain ⟨hxX, hxP⟩ := getLast?_filter hx
      left
      exact ⟨x0, o, xgrid_nonneg hxX, by simpa using hxP, hg0⟩
    · obtain ⟨y0, o, hy0, ho, rfl⟩ := gList_mem hg
      rw [hy0] at hy
      obtain ⟨hyX, hyP⟩ := getLast?_filter hy
      simp only [List.mem_singleton] at ho
      subst ho
      right
      exact ⟨y0, xgrid_nonneg hyX, by simpa using hyP, hg0⟩

end Erdos883.MidSound
