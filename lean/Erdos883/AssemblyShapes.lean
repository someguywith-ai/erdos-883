import Erdos883.Assembly

/-!
# The cycle shapes TU, UU, UU0 (manuscript §"The cycle shapes", agents/r2/PROOFS.md A1)

Indexing (all sequences are `ℕ → ℕ`, only an initial segment matters):

* **TU** (`t ≥ 1`, `j ≥ 1`, `t + j = m + 1`). Block `τ 0..τ (t-1)` (class `T`), bridges
  `w 0..w (j-1)` (units), `u* = w (j-1)`, defect edge `u* — τ 0`. Big vertices
  `bTU = (τ 0, …, τ (t-1), w 0, …, w (j-1))`. Demands: `d < t-1` the `E`-connector between
  `τ d, τ (d+1)`; `d = t-1` the pad (`E`) between `τ (t-1), w 0`; `d ≥ t` the link between
  `w (d-t), w (d-t+1)`. Cycle:
  `u* — τ 0 — e — τ 1 — ⋯ — τ (t-1) — pad — w 0 — l — w 1 — ⋯ — l — u*`.
* **UU** (`t ≥ 0`, `j ≥ 2`, `t + j = m + 1`). Second unit `u'` (the defect partner), block
  `τ 0..τ (t-1)`, bridges `w 0..w (j-2)` with `u* = w (j-2)`, defect edge `u* — u'`. Big vertices
  `bUU = (u', τ 0, …, τ (t-1), w 0, …, w (j-2))`. For `t ≥ 1` demands `0..t` are `E`
  (`u'—τ 0`, connectors, pad), the rest links. For `t = 0` (shape **UU0**) all `j - 1`
  demands are links: `u' — l — w 0 — ⋯ — l — u* — u'`.

In every shape the cycle has exactly `t + j` big vertices and `t + j - 1 = m` demand vertices,
so length `2(t+j) - 1 = 2m + 1`. Link vertices may be `T`-vertices (`T`-links), which must avoid
the block; evens and `T`-links are disjoint classes automatically (parity).
-/

namespace Erdos883

namespace Assembly

open Finset

/-- The block as a finset. -/
def block (t : ℕ) (τ : ℕ → ℕ) : Finset ℕ := (range t).image τ

theorem mem_block {t : ℕ} {τ : ℕ → ℕ} {i : ℕ} (hi : i < t) : τ i ∈ block t τ :=
  Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩

theorem T_ne_U {x y : ℕ} (hx : IsT x) (hy : IsU y) : x ≠ y := by
  rintro rfl; unfold IsT IsU at *; omega

/-! ## TU shape -/

/-- Big vertices of the TU shape: the block, then the bridges (`u*` last). -/
def bTU (t : ℕ) (τ w : ℕ → ℕ) (i : ℕ) : ℕ := if i < t then τ i else w (i - t)

/-- Demand family of the TU shape (`t - 1` connectors, the pad, `j - 1` links). -/
def demandTU (A : Finset ℕ) (t : ℕ) (τ w : ℕ → ℕ) : ℕ → Finset ℕ :=
  demand A (bTU t τ w) t (block t τ)

theorem demandTU_connector (A : Finset ℕ) (t : ℕ) (τ w : ℕ → ℕ) {d : ℕ} (hd : d + 1 < t) :
    demandTU A t τ w d =
      A.filter fun x => IsE x ∧ Nat.Coprime (τ d) x ∧ Nat.Coprime x (τ (d + 1)) := by
  unfold demandTU demand PosClass bTU
  ext x
  simp only [Finset.mem_filter]
  rw [ite_eq_left (by omega : d < t), ite_eq_left (by omega : d < t), ite_eq_left hd]

theorem demandTU_pad (A : Finset ℕ) (t : ℕ) (τ w : ℕ → ℕ) (ht : 1 ≤ t) :
    demandTU A t τ w (t - 1) =
      A.filter fun x => IsE x ∧ Nat.Coprime (τ (t - 1)) x ∧ Nat.Coprime x (w 0) := by
  unfold demandTU demand PosClass bTU
  ext x
  simp only [Finset.mem_filter]
  rw [ite_eq_left (by omega : t - 1 < t), ite_eq_left (by omega : t - 1 < t),
    ite_eq_right (by omega : ¬ t - 1 + 1 < t), show t - 1 + 1 - t = 0 by omega]

theorem demandTU_link (A : Finset ℕ) (t : ℕ) (τ w : ℕ → ℕ) (i : ℕ) :
    demandTU A t τ w (t + i) =
      A.filter fun x => IsLink (block t τ) x ∧ Nat.Coprime (w i) x ∧
        Nat.Coprime x (w (i + 1)) := by
  unfold demandTU demand PosClass bTU
  ext x
  simp only [Finset.mem_filter]
  rw [ite_eq_right (by omega : ¬ t + i < t), ite_eq_right (by omega : ¬ t + i < t),
    ite_eq_right (by omega : ¬ t + i + 1 < t), show t + i - t = i by omega,
    show t + i + 1 - t = i + 1 by omega]

/-- **Cycle assembly, TU shape.** -/
theorem assembly_TU (A : Finset ℕ) (m t j : ℕ) (τ w s : ℕ → ℕ)
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hm : t + j = m + 1)
    (hτA : ∀ i < t, τ i ∈ A) (hτT : ∀ i < t, IsT (τ i))
    (hτ : ∀ i < t, ∀ i' < t, τ i = τ i' → i = i')
    (hwA : ∀ i < j, w i ∈ A) (hwU : ∀ i < j, IsU (w i))
    (hw : ∀ i < j, ∀ i' < j, w i = w i' → i = i')
    (hdef : Nat.Coprime (w (j - 1)) (τ 0))
    (hS : IsSDR m (demandTU A t τ w) s) : HasCycle A (2 * m + 1) := by
  have hcls : ∀ i ≤ m, (i < t ∧ bTU t τ w i = τ i ∧ IsT (bTU t τ w i)) ∨
      (¬ i < t ∧ bTU t τ w i = w (i - t) ∧ IsU (bTU t τ w i)) := by
    intro i hi
    unfold bTU
    by_cases h : i < t
    · left; rw [ite_eq_left h]; exact ⟨h, rfl, hτT i h⟩
    · right; rw [ite_eq_right h]; exact ⟨h, rfl, hwU _ (by omega)⟩
  refine assembly_generic A m (bTU t τ w) t (block t τ) s ?_ ?_ ?_ ?_ ?_ hS
  · intro i hi
    rcases hcls i hi with ⟨h, e, -⟩ | ⟨h, e, -⟩ <;> rw [e]
    · exact hτA i h
    · exact hwA _ (by omega)
  · intro i hi
    rcases hcls i hi with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · intro i hi i' hi' heq
    rcases hcls i hi with ⟨h, e, c⟩ | ⟨h, e, c⟩ <;>
      rcases hcls i' hi' with ⟨h', e', c'⟩ | ⟨h', e', c'⟩
    · rw [e, e'] at heq; exact hτ i h i' h' heq
    · exact absurd heq (T_ne_U c c')
    · exact absurd heq.symm (T_ne_U c' c)
    · rw [e, e'] at heq; have := hw _ (by omega) _ (by omega) heq; omega
  · intro i hi hT
    rcases hcls i hi with ⟨h, e, -⟩ | ⟨h, e, c⟩
    · rw [e]; exact mem_block h
    · exact absurd rfl (T_ne_U hT c)
  · have e1 : bTU t τ w m = w (j - 1) := by
      unfold bTU; rw [ite_eq_right (by omega), show m - t = j - 1 by omega]
    have e0 : bTU t τ w 0 = τ 0 := by unfold bTU; rw [ite_eq_left (by omega)]
    rw [e1, e0]; exact hdef

/-! ## UU and UU0 shapes -/

/-- Big vertices of the UU shape: `u'`, the block, then the bridges (`u*` last). -/
def bUU (t : ℕ) (u' : ℕ) (τ w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then u' else if i ≤ t then τ (i - 1) else w (i - 1 - t)

/-- Number of `E`-demands in the UU shape: `t + 1` (the edge `u' — τ 0`, `t - 1` connectors,
the pad) if `t ≥ 1`, none in shape UU0. -/
def uuE (t : ℕ) : ℕ := if t = 0 then 0 else t + 1

/-- Demand family of the UU/UU0 shape. -/
def demandUU (A : Finset ℕ) (t u' : ℕ) (τ w : ℕ → ℕ) : ℕ → Finset ℕ :=
  demand A (bUU t u' τ w) (uuE t) (block t τ)

/-- **Cycle assembly, UU shape** (including UU0 for `t = 0`). Bridges `w 0..w (j-2)`
(`u* = w (j-2)`) and `u'` are `j` distinct units, `u*` coprime to `u'`. -/
theorem assembly_UU (A : Finset ℕ) (m t j u' : ℕ) (τ w s : ℕ → ℕ)
    (hj : 2 ≤ j) (hm : t + j = m + 1)
    (hτA : ∀ i < t, τ i ∈ A) (hτT : ∀ i < t, IsT (τ i))
    (hτ : ∀ i < t, ∀ i' < t, τ i = τ i' → i = i')
    (hu'A : u' ∈ A) (hu'U : IsU u')
    (hwA : ∀ i < j - 1, w i ∈ A) (hwU : ∀ i < j - 1, IsU (w i))
    (hw : ∀ i < j - 1, ∀ i' < j - 1, w i = w i' → i = i')
    (hu'w : ∀ i < j - 1, w i ≠ u')
    (hdef : Nat.Coprime (w (j - 2)) u')
    (hS : IsSDR m (demandUU A t u' τ w) s) : HasCycle A (2 * m + 1) := by
  have hcls : ∀ i ≤ m, (i = 0 ∧ bUU t u' τ w i = u' ∧ IsU (bUU t u' τ w i)) ∨
      (i ≠ 0 ∧ i ≤ t ∧ bUU t u' τ w i = τ (i - 1) ∧ IsT (bUU t u' τ w i)) ∨
      (i ≠ 0 ∧ ¬ i ≤ t ∧ bUU t u' τ w i = w (i - 1 - t) ∧ IsU (bUU t u' τ w i)) := by
    intro i hi
    unfold bUU
    by_cases h0 : i = 0
    · left; rw [ite_eq_left h0]; exact ⟨h0, rfl, hu'U⟩
    · right
      by_cases h : i ≤ t
      · left; rw [ite_eq_right h0, ite_eq_left h]; exact ⟨h0, h, rfl, hτT _ (by omega)⟩
      · right; rw [ite_eq_right h0, ite_eq_right h]; exact ⟨h0, h, rfl, hwU _ (by omega)⟩
  refine assembly_generic A m (bUU t u' τ w) (uuE t) (block t τ) s ?_ ?_ ?_ ?_ ?_ hS
  · intro i hi
    rcases hcls i hi with ⟨-, e, -⟩ | ⟨h0, h, e, -⟩ | ⟨h0, h, e, -⟩ <;> rw [e]
    · exact hu'A
    · exact hτA _ (by omega)
    · exact hwA _ (by omega)
  · intro i hi
    rcases hcls i hi with ⟨-, -, c⟩ | ⟨-, -, -, c⟩ | ⟨-, -, -, c⟩
    · exact Or.inr c
    · exact Or.inl c
    · exact Or.inr c
  · intro i hi i' hi' heq
    rcases hcls i hi with ⟨h0, e, c⟩ | ⟨h0, h, e, c⟩ | ⟨h0, h, e, c⟩ <;>
      rcases hcls i' hi' with ⟨h0', e', c'⟩ | ⟨h0', h', e', c'⟩ | ⟨h0', h', e', c'⟩
    · omega
    · exact absurd heq.symm (T_ne_U c' c)
    · rw [e, e'] at heq; exact absurd heq.symm (hu'w _ (by omega))
    · exact absurd heq (T_ne_U c c')
    · rw [e, e'] at heq; have := hτ _ (by omega) _ (by omega) heq; omega
    · exact absurd heq (T_ne_U c c')
    · rw [e, e'] at heq; exact absurd heq (hu'w _ (by omega))
    · exact absurd heq.symm (T_ne_U c' c)
    · rw [e, e'] at heq; have := hw _ (by omega) _ (by omega) heq; omega
  · intro i hi hT
    rcases hcls i hi with ⟨-, -, c⟩ | ⟨h0, h, e, -⟩ | ⟨-, -, -, c⟩
    · exact absurd rfl (T_ne_U hT c)
    · rw [e]; exact mem_block (by omega)
    · exact absurd rfl (T_ne_U hT c)
  · have e1 : bUU t u' τ w m = w (j - 2) := by
      unfold bUU; rw [ite_eq_right (by omega), ite_eq_right (by omega), show m - 1 - t = j - 2 by omega]
    have e0 : bUU t u' τ w 0 = u' := by unfold bUU; rw [ite_eq_left rfl]
    rw [e1, e0]; exact hdef

/-- Shape UU0 (`t = 0`, `j = m + 1`): `u' — l — w 0 — ⋯ — l — u* — u'`, all demands are links. -/
theorem assembly_UU0 (A : Finset ℕ) (m u' : ℕ) (w s : ℕ → ℕ) (hm : 1 ≤ m)
    (hu'A : u' ∈ A) (hu'U : IsU u')
    (hwA : ∀ i < m, w i ∈ A) (hwU : ∀ i < m, IsU (w i))
    (hw : ∀ i < m, ∀ i' < m, w i = w i' → i = i')
    (hu'w : ∀ i < m, w i ≠ u')
    (hdef : Nat.Coprime (w (m - 1)) u')
    (hS : IsSDR m (demandUU A 0 u' (fun _ => 0) w) s) : HasCycle A (2 * m + 1) :=
  assembly_UU A m 0 (m + 1) u' (fun _ => 0) w s (by omega) (by omega)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) hu'A hu'U
    (by simpa using hwA) (by simpa using hwU) (by simpa using hw) (by simpa using hu'w)
    (by simpa using hdef) hS

/-- Sanity check: `7 — 3 — 2 — 5 — 4 — 7` as a TU shape with `t = 1`, `j = 2`, `m = 2`
(block `(3)`, bridges `(5, 7)`, pad `2`, link `4`). -/
example : HasCycle {2, 3, 4, 5, 7} 5 := by
  refine assembly_TU {2, 3, 4, 5, 7} 2 1 2 (fun _ => 3) (fun i => if i = 0 then 5 else 7)
    (fun d => if d = 0 then 2 else 4) le_rfl (by norm_num) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_⟩
  all_goals first
    | (intro i hi; interval_cases i <;> decide)
    | decide

end Assembly

end Erdos883
