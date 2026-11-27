import Erdos883.LengthIdentity

/-!
# Cycle assembly (manuscript Lemma `lem:assembly`, agents/p2/REPORT.md §1–2)

This file contains the purely combinatorial core of the finite criterion `C(n)`: strategy data
(bridges, a `T`-block, a defect edge) plus a system of distinct representatives (SDR) for the
`m` demands yields an odd cycle `C_{2m+1}` in `G(A)`.

* `hasCycle_of_alt` : the *alternating* cycle `b 0, s 0, b 1, s 1, …, s (m-1), b m` (and back to
  `b 0` through the defect edge `b m — b 0`) is a cycle of length exactly `2m+1`.
* `demand A b tE blk d` : the candidate set of demand `d` (socket pair `b d, b (d+1)`): elements of
  `A` coprime to both sockets, of class `E` if `d < tE`, otherwise *link* class
  (even, or `≡ 3 mod 6` and outside the block `blk`).
* `assembly_generic` : SDR for the demands ⟹ `HasCycle A (2m+1)`.

The concrete shapes TU / UU / UU0 are in `Erdos883/AssemblyShapes.lean`, the `C(n)` interface in
`Erdos883/AssemblyCn.lean`.
-/

namespace Erdos883

namespace Assembly

open Finset

theorem coe_finRotate_odd (m : ℕ) (i : Fin (2 * m + 1)) :
    ((finRotate (2 * m + 1) i : Fin (2 * m + 1)) : ℕ) =
      if (i : ℕ) = 2 * m then (0 : ℕ) else (i : ℕ) + 1 := by
  rw [coe_finRotate]
  have hl : (i = Fin.last (2 * m)) ↔ (i : ℕ) = 2 * m := by simp [Fin.ext_iff]
  by_cases h : (i : ℕ) = 2 * m
  · rw [ite_eq_left (hl.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hl.1 h')), ite_eq_right h]

/-- **Alternating cycle.** Big vertices `b 0..b m`, small vertices `s 0..s (m-1)`, all distinct,
`s i` coprime to `b i` and `b (i+1)`, and the closing (defect) edge `b m — b 0`: this is a
`C_{2m+1}`. -/
theorem hasCycle_of_alt (A : Finset ℕ) (m : ℕ) (b s : ℕ → ℕ)
    (hbA : ∀ i ≤ m, b i ∈ A) (hsA : ∀ i < m, s i ∈ A)
    (hb : ∀ i ≤ m, ∀ i' ≤ m, b i = b i' → i = i')
    (hs : ∀ i < m, ∀ i' < m, s i = s i' → i = i')
    (hbs : ∀ i ≤ m, ∀ i' < m, b i ≠ s i')
    (hl : ∀ i < m, Nat.Coprime (b i) (s i))
    (hr : ∀ i < m, Nat.Coprime (s i) (b (i + 1)))
    (hd : Nat.Coprime (b m) (b 0)) : HasCycle A (2 * m + 1) := by
  refine ⟨fun i => if (i : ℕ) % 2 = 0 then b (i / 2) else s (i / 2), ?_, ?_, ?_⟩
  · intro i i' h
    have hi := i.isLt; have hi' := i'.isLt
    apply Fin.ext
    simp only at h
    split_ifs at h with h1 h2 h2
    · have := hb _ (by omega) _ (by omega) h; omega
    · exact absurd h (hbs _ (by omega) _ (by omega))
    · exact absurd h.symm (hbs _ (by omega) _ (by omega))
    · have := hs _ (by omega) _ (by omega) h; omega
  · intro i; have hi := i.isLt; simp only; split_ifs
    · exact hbA _ (by omega)
    · exact hsA _ (by omega)
  · intro i
    have hi := i.isLt
    simp only [coe_finRotate_odd]
    by_cases h2m : (i : ℕ) = 2 * m
    · rw [ite_eq_left h2m, ite_eq_left (by omega), ite_eq_left (by omega), h2m,
        Nat.mul_div_cancel_left _ (by norm_num)]
      exact hd
    · rw [ite_eq_right h2m]
      by_cases hp : (i : ℕ) % 2 = 0
      · rw [ite_eq_left hp, ite_eq_right (by omega), show ((i : ℕ) + 1) / 2 = i / 2 by omega]
        exact hl _ (by omega)
      · rw [ite_eq_right hp, ite_eq_left (by omega), show ((i : ℕ) + 1) / 2 = i / 2 + 1 by omega]
        exact hr _ (by omega)

/-! ## Residue classes and demands -/

/-- Class `E`: `x ≡ 2, 4 (mod 6)`. -/
def IsE (x : ℕ) : Prop := x % 6 = 2 ∨ x % 6 = 4

instance : DecidablePred IsE := fun x => by unfold IsE; infer_instance

/-- Admissible *link* vertex: an even number (class `E ∪ S`), or a `T`-vertex outside the block. -/
def IsLink (blk : Finset ℕ) (x : ℕ) : Prop := x % 2 = 0 ∨ (IsT x ∧ x ∉ blk)

instance (blk : Finset ℕ) : DecidablePred (IsLink blk) := fun x => by unfold IsLink; infer_instance

/-- Class requirement at demand position `d`: `E` for `d < tE`, link class otherwise. -/
def PosClass (tE : ℕ) (blk : Finset ℕ) (d x : ℕ) : Prop := if d < tE then IsE x else IsLink blk x

instance (tE : ℕ) (blk : Finset ℕ) (d : ℕ) : DecidablePred (PosClass tE blk d) := fun x => by
  unfold PosClass; split_ifs <;> infer_instance

/-- The candidate set of demand `d`: the sockets are `b d` and `b (d+1)`. -/
def demand (A : Finset ℕ) (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1))

/-- `s` is a system of distinct representatives of `X 0, …, X (m-1)`. -/
def IsSDR (m : ℕ) (X : ℕ → Finset ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ d < m, s d ∈ X d) ∧ ∀ d < m, ∀ d' < m, s d = s d' → d = d'

theorem posClass_parity {tE : ℕ} {blk : Finset ℕ} {d x : ℕ} (h : PosClass tE blk d x) :
    x % 2 = 0 ∨ (IsT x ∧ x ∉ blk) := by
  unfold PosClass at h
  split_ifs at h
  · unfold IsE at h; omega
  · exact h

theorem odd_of_TU {x : ℕ} (h : IsT x ∨ IsU x) : x % 2 = 1 := by
  unfold IsT IsU at h; omega

/-- **Generic cycle assembly.** Big vertices `b 0..b m` in `A`, pairwise distinct, each of class
`T` or `U`; every `T`-big vertex lies in the block `blk`; the defect edge `b m — b 0`; and an SDR
for the `m` demands. Then `G(A)` contains `C_{2m+1}`. -/
theorem assembly_generic (A : Finset ℕ) (m : ℕ) (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ)
    (s : ℕ → ℕ)
    (hbA : ∀ i ≤ m, b i ∈ A) (hbcls : ∀ i ≤ m, IsT (b i) ∨ IsU (b i))
    (hb : ∀ i ≤ m, ∀ i' ≤ m, b i = b i' → i = i')
    (hblk : ∀ i ≤ m, IsT (b i) → b i ∈ blk)
    (hd : Nat.Coprime (b m) (b 0))
    (hS : IsSDR m (demand A b tE blk) s) : HasCycle A (2 * m + 1) := by
  obtain ⟨hmem, hinj⟩ := hS
  have hm : ∀ d < m, s d ∈ A ∧ PosClass tE blk d (s d) ∧ Nat.Coprime (b d) (s d) ∧
      Nat.Coprime (s d) (b (d + 1)) := fun d hd => by
    have := hmem d hd; unfold demand at this; exact Finset.mem_filter.1 this
  refine hasCycle_of_alt A m b s hbA (fun i hi => (hm i hi).1) hb hinj ?_
    (fun i hi => (hm i hi).2.2.1) (fun i hi => (hm i hi).2.2.2) hd
  intro i hi d hd' heq
  have hodd := odd_of_TU (hbcls i hi)
  rcases posClass_parity (hm d hd').2.1 with h2 | ⟨hT, hnb⟩
  · rw [heq] at hodd; omega
  · rw [← heq] at hT hnb; exact hnb (hblk i hi hT)

end Assembly

end Erdos883
