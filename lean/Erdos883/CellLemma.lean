import Erdos883.CellCount
import Erdos883.Lists
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# The Cell Lemma (U3's form, manuscript `lem:cell`), window version  (F2)

## Setting (one population window, positions in `q`-units, relative to the window bottom)

* `G : 𝕜 → β` is the (monotone) model quantile function of the window; model cell `a` has value
  `cellVal G w a = G (a w)` (`a < M`, cell width `w`).
* The real window holds `N` values `x 0, …, x (N-1)` (0-based) with the top-anchored hypothesis
  **(H1)** `G (L - (N - 1 - r)/q) ≤ x r` and **(H2)** `N ≤ L q + 1`; the model cells cover
  `[0, M w] ⊆ [0, L]`; **(H0)** `w q ≥ 1`.  (For the bulk/full shapes `L = M w`; the bridge shape
  `(B)` is the case `L = l - 1/q`, `M = M_B - 1`, see `CellShapes.lean`.)
* Pair lower bounds come from a function `φ` monotone in both socket values (no symmetry needed).
  The real interleave `IL(x)` has the `N - 1` consecutive pairs `pairLB φ x N k`, the model
  interleave `IL(c)` the `M - 1` pairs `pairLB φ c M i`; the two interleave chains are the parities
  of `i`, and a maximal run of selected model pairs in a chain starts at a selected `i` with
  `i < 2` or `i - 2` not selected (`runCount`, = `runsChain` of `AsymBox`).

## Main results

* `cell_window` : for every threshold `v`,
  `#{real pairs with LB ≤ v} < q w · #{model pairs with LB ≤ v} + RUNS(v) + q (L - M w) + q w + 1`;
* `cell_window_dom` : every real pair dominates some model pair (so no real pair lies below the
  smallest model key).

Step 0 (reduction to the worst real list with `N = ⌊L q⌋ + 1`) is inside `cell_window`:
the hypotheses only bound `x` from below pointwise, `x` need not be sorted, and any `N ≤ L q + 1`
is allowed.
-/

namespace Erdos883
namespace Cell

open Finset

variable {𝕜 β γ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Preorder β] [LinearOrder γ]

lemma ilIdx_two_mul (N b : ℕ) : ilIdx N (2 * b) = N - 1 - b := by
  unfold ilIdx; split <;> omega

lemma ilIdx_two_mul_add_one (N b : ℕ) : ilIdx N (2 * b + 1) = b := by
  unfold ilIdx; split <;> omega

lemma ilIdx_two_mul_add_two (N b : ℕ) : ilIdx N (2 * b + 1 + 1) = N - 1 - (b + 1) := by
  unfold ilIdx; split <;> omega

/-- Lower bound of the `k`-th consecutive pair of the heavy/light interleave of
`x 0, …, x (N-1)`: `φ (IL x)_k (IL x)_{k+1}`. -/
def pairLB (φ : β → β → γ) (x : ℕ → β) (N k : ℕ) : γ :=
  φ (x (ilIdx N k)) (x (ilIdx N (k + 1)))

/-- Model cell values `c_a = G (a w)`. -/
def cellVal (G : 𝕜 → β) (w : 𝕜) (a : ℕ) : β := G ((a : 𝕜) * w)

/-- Number of real pairs (of `IL x`, `N` entries) with lower bound `≤ v`. -/
def realCount (φ : β → β → γ) (x : ℕ → β) (N : ℕ) (v : γ) : ℕ :=
  ((range (N - 1)).filter (fun k => pairLB φ x N k ≤ v)).card

/-- Number of model pairs (of `IL c`, `M` cells) with lower bound `≤ v`. The window's model
mass below `v` is `w · selCount`. -/
def selCount (φ : β → β → γ) (G : 𝕜 → β) (w : 𝕜) (M : ℕ) (v : γ) : ℕ :=
  ((range (M - 1)).filter (fun i => pairLB φ (cellVal G w) M i ≤ v)).card

/-- `RUNS(v)` of the window: number of maximal runs of selected model pairs, summed over the two
interleave chains (chain = parity of the pair index). -/
def runCount (φ : β → β → γ) (G : 𝕜 → β) (w : 𝕜) (M : ℕ) (v : γ) : ℕ :=
  ((range (M - 1)).filter (fun i => pairLB φ (cellVal G w) M i ≤ v ∧
    (i < 2 ∨ ¬ pairLB φ (cellVal G w) M (i - 2) ≤ v))).card

/-- Chain bound: real points of one chain whose cell is selected. -/
theorem chain_bound (n A M : ℕ) (hAM : A ≤ M) {P0 q w : 𝕜} (hq : 0 < q) (hw : 0 < w)
    (hP0 : 0 ≤ P0) (μc : ℕ → γ) (v : γ) :
    ((((range n).filter (fun b : ℕ => cellIdx w (P0 + b / q) M < A ∧
        μc (cellIdx w (P0 + b / q) M) ≤ v)).card : ℕ) : 𝕜) ≤
      (w * q) * ((range A).filter (fun a => μc a ≤ v)).card +
        (runStartsBelow ((range A).filter (fun a => μc a ≤ v)) A).card := by
  set S := (range A).filter (fun a => μc a ≤ v) with hS
  set f : ℕ → ℕ := fun b => cellIdx w (P0 + b / q) M with hf
  set T := (range n).filter (fun b : ℕ => f b < A ∧ μc (f b) ≤ v) with hT
  set h : ℕ → ℕ := fun a => ((range n).filter (fun b => f b = a)).card with hh
  have hpos : ∀ b : ℕ, 0 ≤ P0 + (b : 𝕜) / q := fun b => by
    have : 0 ≤ (b : 𝕜) / q := div_nonneg (Nat.cast_nonneg b) hq.le
    linarith
  -- fibers
  have h1 : T.card ≤ ∑ a ∈ S, h a := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := S)]
    · apply sum_le_sum
      intro a _
      apply card_le_card
      intro b hb
      simp only [hT, mem_filter] at hb
      simp only [mem_filter]
      exact ⟨hb.1.1, hb.2⟩
    · intro b hb
      rw [mem_coe, hT, mem_filter] at hb
      rw [mem_coe, hS, mem_filter, mem_range]
      exact hb.2
  have hSA : S.filter (· < A) = S := by
    apply filter_true_of_mem
    intro a ha
    simp only [hS, mem_filter, mem_range] at ha
    exact ha.1
  have H : ∀ s t : ℕ, s ≤ t → t ≤ A →
      (((∑ a ∈ Ico s t, h a : ℕ)) : 𝕜) < ((t : 𝕜) - s) * (w * q) + 1 := by
    intro s t hst htA
    have e : ∑ a ∈ Ico s t, h a =
        ((range n).filter (fun b : ℕ => (s : 𝕜) * w ≤ P0 + b / q ∧ P0 + b / q < (t : 𝕜) * w)).card := by
      rw [card_eq_sum_card_fiberwise (f := f) (t := Ico s t)]
      · apply sum_congr rfl
        intro a ha
        apply congrArg Finset.card
        ext b
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨hb, rfl⟩
          refine ⟨⟨hb, ?_, ?_⟩, rfl⟩
          · exact (le_cellIdx_iff hw (hpos b) (by omega)).mp (mem_Ico.mp ha).1
          · exact (cellIdx_lt_iff hw (hpos b) (by omega)).mp (mem_Ico.mp ha).2
        · rintro ⟨⟨hb, _⟩, rfl⟩; exact ⟨hb, rfl⟩
      · intro b hb
        rw [mem_coe, mem_filter] at hb
        rw [mem_coe]
        exact mem_Ico.mpr ⟨(le_cellIdx_iff hw (hpos b) (by omega)).mpr hb.2.1,
          (cellIdx_lt_iff hw (hpos b) (by omega)).mpr hb.2.2⟩
    rw [e]
    have hst' : (s : 𝕜) * w ≤ (t : 𝕜) * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hw.le
    have := card_spaced_lt P0 q ((s : 𝕜) * w) ((t : 𝕜) * w) hq hst' n
    have e2 : ((t : 𝕜) * w - (s : 𝕜) * w) * q + 1 = ((t : 𝕜) - s) * (w * q) + 1 := by ring
    rw [e2] at this
    exact this
  have h2 := run_sum S h (w * q) A H
  rw [hSA] at h2
  calc ((T.card : ℕ) : 𝕜) ≤ (((∑ a ∈ S, h a : ℕ)) : 𝕜) := by exact_mod_cast h1
    _ ≤ _ := h2

/-- Bounded tail count, as used for the interleave middle. -/
theorem mid_bound (n : ℕ) {P0 q α : 𝕜} (hq : 0 < q) :
    ((((range n).filter (fun b : ℕ => α ≤ P0 + b / q)).card : ℕ) : 𝕜) ≤
      max 0 ((n : 𝕜) - (α - P0) * q) :=
  card_tail_le P0 q α hq n

/-- Images of the two chains of a filtered `range (M-1)`. -/
lemma card_chains_le (M : ℕ) (hM : 1 ≤ M) (p : ℕ → Prop) [DecidablePred p] (S0 S1 : Finset ℕ)
    (h0 : ∀ a ∈ S0, a < M / 2 ∧ p (2 * a)) (h1 : ∀ a ∈ S1, a < (M - 1) / 2 ∧ p (2 * a + 1)) :
    S0.card + S1.card ≤ ((range (M - 1)).filter p).card := by
  have hd : Disjoint (S0.image (fun a => 2 * a)) (S1.image (fun a => 2 * a + 1)) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_image] at hi hi'
    obtain ⟨a, _, rfl⟩ := hi
    obtain ⟨b, _, hb⟩ := hi'
    omega
  have hi0 : (S0.image (fun a => 2 * a)).card = S0.card :=
    card_image_of_injective _ (fun a b (h : 2 * a = 2 * b) => by omega)
  have hi1 : (S1.image (fun a => 2 * a + 1)).card = S1.card :=
    card_image_of_injective _ (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  rw [← hi0, ← hi1, ← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  simp only [mem_union, mem_image] at hi
  simp only [mem_filter, mem_range]
  rcases hi with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · have := h0 a ha; exact ⟨by omega, this.2⟩
  · have := h1 a ha; exact ⟨by omega, this.2⟩

section Core

variable (G : 𝕜 → β) (φ : β → β → γ)

/-- Position facts shared by the proofs. -/
private lemma natsub_cast {M a : ℕ} (h : a + 1 ≤ M) :
    ((M - 1 - a : ℕ) : 𝕜) = (M : 𝕜) - 1 - a := by
  have : ((M - 1 - a : ℕ) : 𝕜) + a + 1 = M := by
    exact_mod_cast (show M - 1 - a + a + 1 = M by omega)
  linarith

/-- **Cell Lemma, worst list** (`N > L q`, U3 Steps 1–6). -/
theorem cell_core (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b')
    {q L w : 𝕜} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 3 ≤ M)
    (hML : (M : 𝕜) * w ≤ L) (hN1 : L * q < N) (hN2 : (N : 𝕜) ≤ L * q + 1)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : 𝕜) - 1 - r) / q) ≤ x r) (v : γ) :
    (realCount φ x N v : 𝕜) <
      q * w * selCount φ G w M v + runCount φ G w M v + q * (L - M * w) + q * w + 1 ∧
    (∀ k, k < N - 1 → ∃ i, i < M - 1 ∧ pairLB φ (cellVal G w) M i ≤ pairLB φ x N k) := by
  classical
  have hw0 : 0 < w := by
    by_contra h
    push Not at h
    have : w * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hwq : 1 / q ≤ w := by rw [div_le_iff₀ hq]; exact hw
  have hN0 : 1 ≤ N := by
    have : (0 : 𝕜) ≤ L * q := by
      have : (0 : 𝕜) ≤ (M : 𝕜) * w := mul_nonneg (Nat.cast_nonneg _) hw0.le
      exact mul_nonneg (by linarith) hq.le
    have : (0 : 𝕜) < N := by linarith
    exact_mod_cast this
  set P0 : 𝕜 := L - ((N : 𝕜) - 1) / q with hP0def
  have hP0 : 0 ≤ P0 := by
    have : ((N : 𝕜) - 1) / q ≤ L := by rw [div_le_iff₀ hq]; linarith
    linarith
  set c : ℕ → β := cellVal G w with hc
  set cell : ℕ → ℕ := fun b => cellIdx w (P0 + (b : 𝕜) / q) M with hcell
  have hpos : ∀ b : ℕ, 0 ≤ P0 + (b : 𝕜) / q := fun b => by
    have : 0 ≤ (b : 𝕜) / q := div_nonneg (Nat.cast_nonneg b) hq.le
    linarith
  -- real values
  have hlo : ∀ b : ℕ, b + 1 ≤ N → G (P0 + (b : 𝕜) / q) ≤ x b := by
    intro b hb
    have := hx b (by omega)
    convert this using 2
    rw [hP0def]; field_simp; ring
  have hhi : ∀ b : ℕ, b + 1 ≤ N → G (L - (b : 𝕜) / q) ≤ x (N - 1 - b) := by
    intro b hb
    have := hx (N - 1 - b) (by omega)
    convert this using 2
    rw [natsub_cast hb]; ring
  have hcG : ∀ (a : ℕ) (s : 𝕜), (a : 𝕜) * w ≤ s → c a ≤ G s := fun a s h => hG h
  have hbq : ∀ b : ℕ, (b : 𝕜) / q ≤ P0 + b / q := fun b => by linarith
  -- cell facts
  have hcell_le : ∀ b : ℕ, ((cell b : ℕ) : 𝕜) * w ≤ P0 + (b : 𝕜) / q := fun b =>
    (le_cellIdx_iff hw0 (hpos b) (cellIdx_le _ _ _)).mp le_rfl
  have hcell_lt : ∀ b : ℕ, cell b < M → P0 + (b : 𝕜) / q < ((cell b : ℕ) + 1) * w :=
    fun b h => lt_of_cellIdx_lt h
  -- the four real pair shapes
  have hρ0 : ∀ b, pairLB φ x N (2 * b) = φ (x (N - 1 - b)) (x b) := by
    intro b; unfold pairLB; rw [ilIdx_two_mul, ilIdx_two_mul_add_one]
  have hρ1 : ∀ b, pairLB φ x N (2 * b + 1) = φ (x b) (x (N - 1 - (b + 1))) := by
    intro b; unfold pairLB; rw [ilIdx_two_mul_add_one, ilIdx_two_mul_add_two]
  have hμ0 : ∀ a, pairLB φ c M (2 * a) = φ (c (M - 1 - a)) (c a) := by
    intro a; unfold pairLB; rw [ilIdx_two_mul, ilIdx_two_mul_add_one]
  have hμ1 : ∀ a, pairLB φ c M (2 * a + 1) = φ (c a) (c (M - 1 - (a + 1))) := by
    intro a; unfold pairLB; rw [ilIdx_two_mul_add_one, ilIdx_two_mul_add_two]
  -- Step 2: domination of non-middle pairs
  have dom0 : ∀ b, b < N / 2 → cell b < M / 2 →
      pairLB φ c M (2 * cell b) ≤ pairLB φ x N (2 * b) := by
    intro b hb ha
    rw [hμ0, hρ0]
    have hlt := hcell_lt b (by omega)
    apply hφ
    · refine le_trans (hcG _ _ ?_) (hhi b (by omega))
      rw [natsub_cast (by omega)]
      have e : ((M : 𝕜) - 1 - (cell b : ℕ)) * w = M * w - ((cell b : ℕ) + 1) * w := by ring
      rw [e]; linarith [hbq b]
    · exact le_trans (hcG _ _ (hcell_le b)) (hlo b (by omega))
  have dom1 : ∀ b, b < (N - 1) / 2 → cell b < (M - 1) / 2 →
      pairLB φ c M (2 * cell b + 1) ≤ pairLB φ x N (2 * b + 1) := by
    intro b hb ha
    rw [hμ1, hρ1]
    have hlt := hcell_lt b (by omega)
    apply hφ
    · exact le_trans (hcG _ _ (hcell_le b)) (hlo b (by omega))
    · refine le_trans (hcG _ _ ?_) (hhi (b + 1) (by omega))
      rw [natsub_cast (by omega)]
      have e : ((M : 𝕜) - 1 - ((cell b : ℕ) + 1 : ℕ)) * w =
          M * w - ((cell b : ℕ) + 1) * w - w := by push_cast; ring
      rw [e]
      have e2 : (((b + 1 : ℕ) : 𝕜)) / q = (b : 𝕜) / q + 1 / q := by push_cast; ring
      rw [e2]
      linarith [hbq b]
  -- middle pairs dominate the last chain-1 model pair `i* = 2 (A1 - 1) + 1`
  have hA1 : 1 ≤ (M - 1) / 2 := by omega
  have hM2 : 2 * (((M / 2 : ℕ)) : 𝕜) ≤ M := by exact_mod_cast (show 2 * (M / 2) ≤ M by omega)
  have hLq : (N : 𝕜) - 1 ≤ L * q := by linarith
  have midμ : pairLB φ c M (2 * ((M - 1) / 2 - 1) + 1) = φ (c ((M - 1) / 2 - 1)) (c (M / 2)) := by
    rw [hμ1]; congr 2; omega
  have mid0 : ∀ b, b < N / 2 → ((M / 2 : ℕ) : 𝕜) * w ≤ P0 + (b : 𝕜) / q →
      pairLB φ c M (2 * ((M - 1) / 2 - 1) + 1) ≤ pairLB φ x N (2 * b) := by
    intro b hb hpb
    rw [midμ, hρ0]
    have hb2 : 2 * (b : 𝕜) ≤ N - 2 := by
      have : 2 * b + 2 ≤ N := by omega
      have : ((2 * b + 2 : ℕ) : 𝕜) ≤ N := by exact_mod_cast this
      push_cast at this; linarith
    have hPb : P0 + (b : 𝕜) / q ≤ L - (b : 𝕜) / q := by
      rw [hP0def]
      have : (2 * (b : 𝕜)) / q ≤ ((N : 𝕜) - 1) / q :=
        div_le_div_of_nonneg_right (by linarith) hq.le
      have e : (2 * (b : 𝕜)) / q = (b : 𝕜) / q + (b : 𝕜) / q := by ring
      linarith
    have hA : ((((M - 1) / 2 - 1 : ℕ)) : 𝕜) ≤ ((M / 2 : ℕ) : 𝕜) := by
      exact_mod_cast (show (M - 1) / 2 - 1 ≤ M / 2 by omega)
    apply hφ
    · refine le_trans (hcG _ _ ?_) (hhi b (by omega))
      have := mul_le_mul_of_nonneg_right hA hw0.le
      linarith
    · exact le_trans (hcG _ _ hpb) (hlo b (by omega))
  have mid1 : ∀ b, b < (N - 1) / 2 → (((M - 1) / 2 : ℕ) : 𝕜) * w ≤ P0 + (b : 𝕜) / q →
      pairLB φ c M (2 * ((M - 1) / 2 - 1) + 1) ≤ pairLB φ x N (2 * b + 1) := by
    intro b hb hpb
    rw [midμ, hρ1]
    have hA : ((((M - 1) / 2 - 1 : ℕ)) : 𝕜) ≤ (((M - 1) / 2 : ℕ) : 𝕜) := by
      exact_mod_cast (show (M - 1) / 2 - 1 ≤ (M - 1) / 2 by omega)
    apply hφ
    · refine le_trans (hcG _ _ ?_) (hlo b (by omega))
      have := mul_le_mul_of_nonneg_right hA hw0.le
      linarith
    · refine le_trans (hcG _ _ ?_) (hhi (b + 1) (by omega))
      have hb2 : 2 * ((b + 1 : ℕ) : 𝕜) ≤ L * q := by
        have : 2 * (b + 1) + 1 ≤ N := by omega
        have : ((2 * (b + 1) + 1 : ℕ) : 𝕜) ≤ N := by exact_mod_cast this
        push_cast at this ⊢; linarith
      have h1 : 2 * (((b + 1 : ℕ) : 𝕜) / q) ≤ L := by
        rw [mul_div_assoc', div_le_iff₀ hq]; exact hb2
      have h2 := mul_le_mul_of_nonneg_right hM2 hw0.le
      linarith
  -- domination claim
  have hdom : ∀ k, k < N - 1 → ∃ i, i < M - 1 ∧ pairLB φ c M i ≤ pairLB φ x N k := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
    · by_cases ha : cell b < M / 2
      · exact ⟨2 * cell b, by omega, dom0 b (by omega) ha⟩
      · refine ⟨2 * ((M - 1) / 2 - 1) + 1, by omega, mid0 b (by omega) ?_⟩
        exact (le_cellIdx_iff (M := M) (s := M / 2) hw0 (hpos b) (by omega)).mp (not_lt.mp ha)
    · by_cases ha : cell b < (M - 1) / 2
      · exact ⟨2 * cell b + 1, by omega, dom1 b (by omega) ha⟩
      · refine ⟨2 * ((M - 1) / 2 - 1) + 1, by omega, mid1 b (by omega) ?_⟩
        exact (le_cellIdx_iff (M := M) (s := (M - 1) / 2) hw0 (hpos b) (by omega)).mp (not_lt.mp ha)
  refine ⟨?_, hdom⟩
  -- Steps 3–6: counting
  set T0 := (range (N / 2)).filter (fun b : ℕ => cell b < M / 2 ∧
    (fun a => pairLB φ c M (2 * a)) (cell b) ≤ v) with hT0
  set T1 := (range ((N - 1) / 2)).filter (fun b : ℕ => cell b < (M - 1) / 2 ∧
    (fun a => pairLB φ c M (2 * a + 1)) (cell b) ≤ v) with hT1
  set D0 := (range (N / 2)).filter (fun b : ℕ => ((M / 2 : ℕ) : 𝕜) * w ≤ P0 + b / q) with hD0
  set D1 := (range ((N - 1) / 2)).filter
    (fun b : ℕ => (((M - 1) / 2 : ℕ) : 𝕜) * w ≤ P0 + b / q) with hD1
  have hsplit : realCount φ x N v ≤ T0.card + D0.card + (T1.card + D1.card) := by
    unfold realCount
    have hsub : (range (N - 1)).filter (fun k => pairLB φ x N k ≤ v) ⊆
        (T0 ∪ D0).image (fun b => 2 * b) ∪ (T1 ∪ D1).image (fun b => 2 * b + 1) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk
      simp only [mem_union, mem_image]
      rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
      · left; refine ⟨b, ?_, rfl⟩
        by_cases ha : cell b < M / 2
        · left; simp only [hT0, mem_filter, mem_range]
          exact ⟨by omega, ha, le_trans (dom0 b (by omega) ha) hk.2⟩
        · right; simp only [hD0, mem_filter, mem_range]
          exact ⟨by omega, (le_cellIdx_iff (M := M) (s := M / 2) hw0 (hpos b) (by omega)).mp (not_lt.mp ha)⟩
      · right; refine ⟨b, ?_, rfl⟩
        by_cases ha : cell b < (M - 1) / 2
        · left; simp only [hT1, mem_filter, mem_range]
          exact ⟨by omega, ha, le_trans (dom1 b (by omega) ha) hk.2⟩
        · right; simp only [hD1, mem_filter, mem_range]
          exact ⟨by omega, (le_cellIdx_iff (M := M) (s := (M - 1) / 2) hw0 (hpos b) (by omega)).mp (not_lt.mp ha)⟩
    refine le_trans (card_le_card hsub) ?_
    refine le_trans (card_union_le _ _) ?_
    refine add_le_add (le_trans card_image_le (card_union_le _ _))
      (le_trans card_image_le (card_union_le _ _))
  -- chains
  set S0 := (range (M / 2)).filter (fun a => pairLB φ c M (2 * a) ≤ v) with hS0
  set S1 := (range ((M - 1) / 2)).filter (fun a => pairLB φ c M (2 * a + 1) ≤ v) with hS1
  have hT0b := chain_bound (N / 2) (M / 2) M (by omega) hq hw0 hP0
    (fun a => pairLB φ c M (2 * a)) v
  have hT1b := chain_bound ((N - 1) / 2) ((M - 1) / 2) M (by omega) hq hw0 hP0
    (fun a => pairLB φ c M (2 * a + 1)) v
  have hsel : S0.card + S1.card ≤ selCount φ G w M v := by
    unfold selCount
    apply card_chains_le M (by omega)
    · intro a ha; simp only [hS0, mem_filter, mem_range] at ha; exact ha
    · intro a ha; simp only [hS1, mem_filter, mem_range] at ha; exact ha
  have hrun : (runStartsBelow S0 (M / 2)).card + (runStartsBelow S1 ((M - 1) / 2)).card ≤
      runCount φ G w M v := by
    unfold runCount
    apply card_chains_le M (by omega)
    · intro a ha
      simp only [runStartsBelow, hS0, mem_filter, mem_range] at ha
      refine ⟨ha.2.1, ha.1.2, ?_⟩
      rcases ha.2.2 with h0 | h0
      · left; omega
      · right
        have e : 2 * a - 2 = 2 * (a - 1) := by omega
        rw [e]; intro hle; exact h0 ⟨by omega, hle⟩
    · intro a ha
      simp only [runStartsBelow, hS1, mem_filter, mem_range] at ha
      refine ⟨ha.2.1, ha.1.2, ?_⟩
      rcases ha.2.2 with h0 | h0
      · left; omega
      · by_cases ha0 : a = 0
        · left; omega
        right
        have e : 2 * a + 1 - 2 = 2 * (a - 1) + 1 := by omega
        rw [e]; intro hle; exact h0 ⟨by omega, hle⟩
  -- middle
  have hD0b := mid_bound (N / 2) (P0 := P0) (α := ((M / 2 : ℕ) : 𝕜) * w) hq
  have hD1b := mid_bound ((N - 1) / 2) (P0 := P0) (α := (((M - 1) / 2 : ℕ) : 𝕜) * w) hq
  -- arithmetic
  set θ := w * q with hθ
  have hθ1 : 1 ≤ θ := hw
  have hMθ : (M : 𝕜) * θ ≤ L * q := by
    rw [hθ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hML hq.le
  have hP0q : P0 * q = L * q - ((N : 𝕜) - 1) := by
    rw [hP0def, sub_mul, div_mul_cancel₀ _ hq.ne']
  have nN : ((N / 2 : ℕ) : 𝕜) + (((N - 1) / 2 : ℕ) : 𝕜) = (N : 𝕜) - 1 := by
    have : N / 2 + (N - 1) / 2 + 1 = N := by omega
    have : ((N / 2 + (N - 1) / 2 + 1 : ℕ) : 𝕜) = N := by exact_mod_cast this
    push_cast at this; linarith
  have nM : ((M / 2 : ℕ) : 𝕜) + (((M - 1) / 2 : ℕ) : 𝕜) = (M : 𝕜) - 1 := by
    have : M / 2 + (M - 1) / 2 + 1 = M := by omega
    have : ((M / 2 + (M - 1) / 2 + 1 : ℕ) : 𝕜) = M := by exact_mod_cast this
    push_cast at this; linarith
  have n0 : (N : 𝕜) - 1 ≤ 2 * ((N / 2 : ℕ) : 𝕜) := by
    have : ((N - 1 + 1 : ℕ) : 𝕜) ≤ ((2 * (N / 2) + 1 : ℕ) : 𝕜) := by
      exact_mod_cast (show N - 1 + 1 ≤ 2 * (N / 2) + 1 by omega)
    push_cast [Nat.cast_sub hN0] at this; linarith
  have n1 : (N : 𝕜) - 2 ≤ 2 * (((N - 1) / 2 : ℕ) : 𝕜) := by
    have : ((N : ℕ) : 𝕜) ≤ ((2 * ((N - 1) / 2) + 2 : ℕ) : 𝕜) := by
      exact_mod_cast (show N ≤ 2 * ((N - 1) / 2) + 2 by omega)
    push_cast at this; linarith
  have m1 : 2 * (((M - 1) / 2 : ℕ) : 𝕜) ≤ (M : 𝕜) - 1 := by
    have : ((2 * ((M - 1) / 2) + 1 : ℕ) : 𝕜) ≤ ((M : ℕ) : 𝕜) := by
      exact_mod_cast (show 2 * ((M - 1) / 2) + 1 ≤ M by omega)
    push_cast at this; linarith
  have hm0θ : 2 * (((M / 2 : ℕ) : 𝕜) * θ) ≤ M * θ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM2 (by linarith)
  have hm1θ : 2 * ((((M - 1) / 2 : ℕ) : 𝕜) * θ) ≤ ((M : 𝕜) - 1) * θ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right m1 (by linarith)
  have hsumθ : ((M / 2 : ℕ) : 𝕜) * θ + (((M - 1) / 2 : ℕ) : 𝕜) * θ = ((M : 𝕜) - 1) * θ := by
    rw [← add_mul, nM]
  have ex0 : (((M / 2 : ℕ) : 𝕜) * w - P0) * q = ((M / 2 : ℕ) : 𝕜) * θ - P0 * q := by
    rw [hθ]; ring
  have ex1 : ((((M - 1) / 2 : ℕ) : 𝕜) * w - P0) * q = (((M - 1) / 2 : ℕ) : 𝕜) * θ - P0 * q := by
    rw [hθ]; ring
  rw [ex0] at hD0b
  rw [ex1] at hD1b
  have hx0 : 0 ≤ ((N / 2 : ℕ) : 𝕜) - (((M / 2 : ℕ) : 𝕜) * θ - P0 * q) := by
    rw [hP0q]; linarith
  have hx1 : 0 ≤ (((N - 1) / 2 : ℕ) : 𝕜) - ((((M - 1) / 2 : ℕ) : 𝕜) * θ - P0 * q) := by
    rw [hP0q]; linarith
  rw [max_eq_right hx0] at hD0b
  rw [max_eq_right hx1] at hD1b
  have hsel' : θ * ((S0.card : 𝕜) + S1.card) ≤ θ * (selCount φ G w M v : 𝕜) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hsel) (by linarith)
  have hrun' : ((runStartsBelow S0 (M / 2)).card : 𝕜) + (runStartsBelow S1 ((M - 1) / 2)).card ≤
      (runCount φ G w M v : 𝕜) := by exact_mod_cast hrun
  have hsplit' : (realCount φ x N v : 𝕜) ≤ (T0.card : 𝕜) + D0.card + (T1.card + D1.card) := by
    exact_mod_cast hsplit
  have eT : q * w * (selCount φ G w M v : 𝕜) + runCount φ G w M v + q * (L - M * w) + q * w + 1
      = θ * (selCount φ G w M v : 𝕜) + runCount φ G w M v + (L * q - M * θ) + θ + 1 := by
    rw [hθ]; ring
  rw [eT]
  have e3 : θ * ((S0.card : 𝕜) + S1.card) = θ * S0.card + θ * S1.card := by ring
  rw [hP0q] at hD0b hD1b
  have hmid : ((N / 2 : ℕ) : 𝕜) - (((M / 2 : ℕ) : 𝕜) * θ - (L * q - ((N : 𝕜) - 1))) +
      ((((N - 1) / 2 : ℕ) : 𝕜) - ((((M - 1) / 2 : ℕ) : 𝕜) * θ - (L * q - ((N : 𝕜) - 1))))
      < L * q - M * θ + θ + 1 := by
    have e4 : ((M : 𝕜) - 1) * θ = M * θ - θ := by ring
    linarith
  have hT0' : ((T0.card : ℕ) : 𝕜) ≤ θ * S0.card + (runStartsBelow S0 (M / 2)).card := hT0b
  have hT1' : ((T1.card : ℕ) : 𝕜) ≤ θ * S1.card + (runStartsBelow S1 ((M - 1) / 2)).card := hT1b
  linarith

/-- Index comparison behind Step 0: the interleave of a longer list (`N ≤ N'`) places its `k`-th
entry at least as low (counted from the top) as the shorter list does. -/
lemma ilIdx_top_le {N N' k : ℕ} (hk : k < N) (hNN : N ≤ N') :
    N - 1 - ilIdx N k ≤ N' - 1 - ilIdx N' k := by
  unfold ilIdx; split <;> omega

/-- **Cell Lemma (window form, including Step 0).**  Any real list `x` of length `N` with
(H1) `G (L - (N - 1 - r)/q) ≤ x r` and (H2) `N ≤ L q + 1`, in a window whose `M ≥ 3` model cells
of width `w` (H0: `w q ≥ 1`) cover `[0, M w] ⊆ [0, L]`, satisfies for every threshold `v`
  `#{k < N - 1 : LB_k ≤ v} < q w · selCount(v) + RUNS(v) + q (L - M w) + q w + 1`,
and every real pair dominates some model pair.  (`hArch` is automatic over `ℚ`, see
`cell_window_rat`.) -/
theorem cell_window (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b')
    {q L w : 𝕜} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 3 ≤ M)
    (hML : (M : 𝕜) * w ≤ L) (hN : (N : 𝕜) ≤ L * q + 1) (hArch : ∃ n : ℕ, L * q < n)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : 𝕜) - 1 - r) / q) ≤ x r) (v : γ) :
    (realCount φ x N v : 𝕜) <
      q * w * selCount φ G w M v + runCount φ G w M v + q * (L - M * w) + q * w + 1 ∧
    (∀ k, k < N - 1 → ∃ i, i < M - 1 ∧ pairLB φ (cellVal G w) M i ≤ pairLB φ x N k) := by
  classical
  have hw0 : 0 < w := by
    by_contra h
    push Not at h
    have : w * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hLq0 : 0 ≤ L * q := by
    have : (0 : 𝕜) ≤ (M : 𝕜) * w := mul_nonneg (Nat.cast_nonneg _) hw0.le
    exact mul_nonneg (by linarith) hq.le
  -- the worst list length `Nmax = ⌊L q⌋ + 1`
  set Nmax := Nat.find hArch with hNmax
  have hN1 : L * q < Nmax := Nat.find_spec hArch
  have hNmax0 : 1 ≤ Nmax := by
    by_contra h
    have : Nmax = 0 := by omega
    rw [this] at hN1; simp at hN1; linarith
  have hN2 : (Nmax : 𝕜) ≤ L * q + 1 := by
    have := Nat.find_min hArch (show Nmax - 1 < Nmax by omega)
    rw [not_lt] at this
    have e : ((Nmax - 1 : ℕ) : 𝕜) = (Nmax : 𝕜) - 1 := by rw [Nat.cast_sub hNmax0]; simp
    rw [e] at this; linarith
  have hNN : N ≤ Nmax := by
    have : (N : 𝕜) < Nmax + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  set x' : ℕ → β := fun r => G (L - ((Nmax : 𝕜) - 1 - r) / q) with hx'
  obtain ⟨hcnt, hdom⟩ := cell_core G φ hG hφ hq hw hM hML hN1 hN2 x' (fun r _ => le_rfl) v
  -- Step 0: the real pairs dominate the first `N - 1` pairs of the worst list
  have hent : ∀ k, k < N → x' (ilIdx Nmax k) ≤ x (ilIdx N k) := by
    intro k hk
    have hj : ilIdx N k < N := ilIdx_lt hk
    have hj' : ilIdx Nmax k < Nmax := ilIdx_lt (by omega)
    refine le_trans (hG ?_) (hx _ hj)
    have h1 := ilIdx_top_le hk hNN
    have h2 : ((N - 1 - ilIdx N k : ℕ) : 𝕜) ≤ ((Nmax - 1 - ilIdx Nmax k : ℕ) : 𝕜) := by
      exact_mod_cast h1
    rw [natsub_cast (by omega), natsub_cast (by omega)] at h2
    have : ((N : 𝕜) - 1 - (ilIdx N k : ℕ)) / q ≤ ((Nmax : 𝕜) - 1 - (ilIdx Nmax k : ℕ)) / q :=
      div_le_div_of_nonneg_right h2 hq.le
    linarith
  have hpair : ∀ k, k < N - 1 → pairLB φ x' Nmax k ≤ pairLB φ x N k := fun k hk =>
    hφ _ _ _ _ (hent k (by omega)) (hent (k + 1) (by omega))
  refine ⟨?_, fun k hk => ?_⟩
  · have hle : realCount φ x N v ≤ realCount φ x' Nmax v := by
      unfold realCount
      apply card_le_card
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      exact ⟨by omega, le_trans (hpair k hk.1) hk.2⟩
    have : (realCount φ x N v : 𝕜) ≤ realCount φ x' Nmax v := by exact_mod_cast hle
    linarith
  · obtain ⟨i, hi, hle⟩ := hdom k (by omega)
    exact ⟨i, hi, le_trans hle (hpair k hk)⟩

end Core

/-- Over `ℚ` every number is below some natural number. -/
theorem rat_exists_nat_gt (r : ℚ) : ∃ n : ℕ, r < n := by
  refine ⟨r.num.natAbs + 1, ?_⟩
  have h1 : (r.num : ℚ) / r.den = r := Rat.num_div_den r
  have hd : (1 : ℚ) ≤ r.den := by exact_mod_cast r.pos
  have h2 : (r.num : ℚ) ≤ (r.num.natAbs : ℚ) := by
    rw [Nat.cast_natAbs]; exact_mod_cast le_abs_self r.num
  rcases le_or_gt r.num 0 with h | h
  · have : (r.num : ℚ) ≤ 0 := by exact_mod_cast h
    have : r ≤ 0 := by
      calc r = (r.num : ℚ) / r.den := h1.symm
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (by linarith)
    push_cast; linarith [(Nat.cast_nonneg r.num.natAbs : (0:ℚ) ≤ _)]
  · have h0 : (0 : ℚ) ≤ r.num := by exact_mod_cast h.le
    have : r ≤ r.num := by
      calc r = (r.num : ℚ) / r.den := h1.symm
        _ ≤ r.num := div_le_self h0 hd
    push_cast; linarith

/-- `cell_window` over `ℚ` (no Archimedean hypothesis). -/
theorem cell_window_rat {β γ : Type*} [Preorder β] [LinearOrder γ] (G : ℚ → β) (φ : β → β → γ)
    (hG : Monotone G) (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b')
    {q L w : ℚ} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 3 ≤ M)
    (hML : (M : ℚ) * w ≤ L) (hN : (N : ℚ) ≤ L * q + 1)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : ℚ) - 1 - r) / q) ≤ x r) (v : γ) :
    (realCount φ x N v : ℚ) <
      q * w * selCount φ G w M v + runCount φ G w M v + q * (L - M * w) + q * w + 1 ∧
    (∀ k, k < N - 1 → ∃ i, i < M - 1 ∧ pairLB φ (cellVal G w) M i ≤ pairLB φ x N k) :=
  cell_window G φ hG hφ hq hw hM hML hN (rat_exists_nat_gt _) x hx v

end Cell
end Erdos883
