import Erdos883.CellLemma
import Erdos883.AsymBox
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Cell Lemma ↔ certificate evaluator: run counts and chain splitting  (F2)

Glue between the abstract window counts of `CellLemma.lean` (`selCount`, `runCount`, indexed by
the pair index `i` of the model interleave) and the evaluator of `AsymBox.lean` / `MidBox.lean`
(`runsChain` on the per-chain list of lower bounds in position order, `runsAt` = sum over chains).

* `selCount_eq_chains`, `runCount_eq_chains` : the pair-indexed counts are the sums over the two
  chains (chain `c` = pairs `2a + c`, `a < A_c`, `A_0 = M/2`, `A_1 = (M-1)/2`).
* `runsChain_eq` : `runsChain v l none` = number of `a < |l|` with `l[a] ≤ v` and
  (`a = 0` or `v < l[a-1]`).
* `runsChain_chain` : for the chain list `(List.range A).map μ` this is
  `#runStartsBelow {a < A | μ a ≤ v} A`; with `runCount_eq_chains` this identifies `RUNS(v)` of a
  window with the sum of `runsChain` over its two chains.
-/

set_option linter.unusedSectionVars false

namespace Erdos883
namespace Cell

open Finset

lemma card_filter_range_succ (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range (n + 1)).filter p).card =
      (if p 0 then 1 else 0) + ((range n).filter (fun a => p (a + 1))).card := by
  rw [card_filter, card_filter, sum_range_succ', add_comm]

/-- `prevOK v prev`: the run-start condition at the first entry of a chain. -/
def prevOK (v : ℚ) : Option ℚ → Prop
  | none => True
  | some p => v < p

instance (v : ℚ) (o : Option ℚ) : Decidable (prevOK v o) := by
  cases o <;> unfold prevOK <;> infer_instance

/-- `runsChain` as a count of run starts. -/
theorem runsChain_eq (v : ℚ) : ∀ (l : List ℚ) (prev : Option ℚ),
    Asym.Box.runsChain v l prev =
      ((range l.length).filter (fun a => l.getD a 0 ≤ v ∧ (a = 0 → prevOK v prev) ∧
        (0 < a → v < l.getD (a - 1) 0))).card
  | [], prev => by simp [Asym.Box.runsChain]
  | lb :: r, prev => by
    simp only [Asym.Box.runsChain]
    rw [runsChain_eq v r (some lb), List.length_cons, card_filter_range_succ]
    congr 1
    · cases prev <;> simp [prevOK]
    · congr 1
      apply filter_congr
      intro a _
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [prevOK]
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        simp [prevOK]

/-- `runsChain` of a chain list `(μ 0, …, μ (A-1))` is the number of run starts of the selected
set `{a < A | μ a ≤ v}` (the per-chain `RUNS` of `CellLemma`). -/
theorem runsChain_chain (v : ℚ) (A : ℕ) (μ : ℕ → ℚ) :
    Asym.Box.runsChain v ((List.range A).map μ) none =
      (runStartsBelow ((range A).filter (fun a => μ a ≤ v)) A).card := by
  rw [runsChain_eq, List.length_map, List.length_range]
  unfold runStartsBelow
  rw [filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro a ha
  rw [mem_range] at ha
  have e1 : ((List.range A).map μ).getD a 0 = μ a := by
    rw [List.getD_eq_getElem?_getD]; simp [ha]
  rw [e1]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, ha, ?_⟩
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · exact Or.inl h0
    · right
      have := h3 hpos
      rw [List.getD_eq_getElem?_getD] at this
      simp [show a - 1 < A by omega] at this
      rw [mem_filter, mem_range]
      intro h; exact absurd h.2 (not_le.mpr this)
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, fun _ => trivial, fun hpos => ?_⟩
    rw [List.getD_eq_getElem?_getD]
    simp only [show a - 1 < A by omega, List.getElem?_map, List.getElem?_range, Option.map_some,
      Option.getD_some]
    rcases h3 with h0 | h3
    · omega
    · rw [mem_filter, mem_range] at h3
      by_contra hle
      exact h3 ⟨by omega, not_lt.mp hle⟩

variable {𝕜 β γ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Preorder β] [LinearOrder γ]

lemma filter_range_chains (M : ℕ) (hM : 1 ≤ M) (p : ℕ → Prop) [DecidablePred p] :
    ((range (M - 1)).filter p).card =
      ((range (M / 2)).filter (fun a => p (2 * a))).card +
        ((range ((M - 1) / 2)).filter (fun a => p (2 * a + 1))).card := by
  have hd : Disjoint (((range (M / 2)).filter (fun a => p (2 * a))).image (fun a => 2 * a))
      (((range ((M - 1) / 2)).filter (fun a => p (2 * a + 1))).image (fun a => 2 * a + 1)) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_image] at hi hi'
    obtain ⟨a, _, rfl⟩ := hi
    obtain ⟨b, _, hb⟩ := hi'
    omega
  have e0 := card_image_of_injective ((range (M / 2)).filter (fun a => p (2 * a)))
    (f := fun a => 2 * a) (fun a b (h : 2 * a = 2 * b) => by omega)
  have e1 := card_image_of_injective ((range ((M - 1) / 2)).filter (fun a => p (2 * a + 1)))
    (f := fun a => 2 * a + 1) (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  rw [← e0, ← e1, ← card_union_of_disjoint hd]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range, mem_union, mem_image]
  constructor
  · rintro ⟨hi, hp⟩
    rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
    · exact Or.inl ⟨a, ⟨by omega, hp⟩, rfl⟩
    · exact Or.inr ⟨a, ⟨by omega, hp⟩, rfl⟩
  · rintro (⟨a, ⟨ha, hp⟩, rfl⟩ | ⟨a, ⟨ha, hp⟩, rfl⟩)
    · exact ⟨by omega, hp⟩
    · exact ⟨by omega, hp⟩

/-- `selCount` is the sum of the selected counts of the two chains. -/
theorem selCount_eq_chains (φ : β → β → γ) (G : 𝕜 → β) (w : 𝕜) {M : ℕ} (hM : 1 ≤ M) (v : γ) :
    selCount φ G w M v =
      ((range (M / 2)).filter (fun a => pairLB φ (cellVal G w) M (2 * a) ≤ v)).card +
        ((range ((M - 1) / 2)).filter (fun a => pairLB φ (cellVal G w) M (2 * a + 1) ≤ v)).card :=
  filter_range_chains M hM _

/-- `runCount` (`RUNS(v)` of a window) is the sum over the two chains of the number of maximal
runs of selected cells. -/
theorem runCount_eq_chains (φ : β → β → γ) (G : 𝕜 → β) (w : 𝕜) {M : ℕ} (hM : 1 ≤ M) (v : γ) :
    runCount φ G w M v =
      (runStartsBelow ((range (M / 2)).filter
          (fun a => pairLB φ (cellVal G w) M (2 * a) ≤ v)) (M / 2)).card +
        (runStartsBelow ((range ((M - 1) / 2)).filter
          (fun a => pairLB φ (cellVal G w) M (2 * a + 1) ≤ v)) ((M - 1) / 2)).card := by
  unfold runCount
  rw [filter_range_chains M hM]
  congr 1
  · unfold runStartsBelow
    rw [filter_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨ha, h1, h2⟩
      refine ⟨ha, h1, ha, ?_⟩
      rcases h2 with h2 | h2
      · left; omega
      · rcases Nat.eq_zero_or_pos a with h0 | hpos
        · exact Or.inl h0
        · right; rw [show 2 * a - 2 = 2 * (a - 1) by omega] at h2
          exact fun h => h2 h.2
    · rintro ⟨ha, h1, -, h2⟩
      refine ⟨ha, h1, ?_⟩
      rcases h2 with h2 | h2
      · left; omega
      · right; rw [show 2 * a - 2 = 2 * (a - 1) by omega]
        exact fun h => h2 ⟨by omega, h⟩
  · unfold runStartsBelow
    rw [filter_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨ha, h1, h2⟩
      refine ⟨ha, h1, ha, ?_⟩
      rcases Nat.eq_zero_or_pos a with h0 | hpos
      · exact Or.inl h0
      · rcases h2 with h2 | h2
        · omega
        · right; rw [show 2 * a + 1 - 2 = 2 * (a - 1) + 1 by omega] at h2
          exact fun h => h2 h.2
    · rintro ⟨ha, h1, -, h2⟩
      refine ⟨ha, h1, ?_⟩
      rcases h2 with h2 | h2
      · left; omega
      · rcases Nat.eq_zero_or_pos a with h0 | hpos
        · left; omega
        · right; rw [show 2 * a + 1 - 2 = 2 * (a - 1) + 1 by omega]
          exact fun h => h2 ⟨by omega, h⟩

end Cell
end Erdos883
