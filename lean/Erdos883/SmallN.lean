import Erdos883.TheoremP

/-!
# The main conjecture for all `n ≤ 17`

For `n ≤ 11` only `m = 1` occurs (Theorem P). For `12 ≤ n ≤ 17` the values `m ∈ {1, 2}`
occur; `m = 2` (a 5-cycle) is handled by a *covering certificate*: an explicit list `L` of
5-cycles of `G([1,n])` such that every `D ⊆ [1,n]` of size `n - f n - 1` misses one of them
entirely. Since a set with `|A| > f n` contains some `B` with `|B| = f n + 1`, i.e.
`B = [1,n] \ D`, this gives a 5-cycle in `A`. The certificates (found by a greedy set cover,
`20–35` cycles each) are checked by `decide +kernel` (kernel evaluation; no `native_decide`).
-/

namespace Erdos883

open Finset

/-- A candidate 5-cycle `(a,b,c,d,e)`: distinct, cyclically coprime, inside `[1,n]`. -/
def Cyc5Ok (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let a := v.1; let b := v.2.1; let c := v.2.2.1; let d := v.2.2.2.1; let e := v.2.2.2.2
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
  Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c d ∧ Nat.Coprime d e ∧ Nat.Coprime e a ∧
  a ∈ Icc 1 n ∧ b ∈ Icc 1 n ∧ c ∈ Icc 1 n ∧ d ∈ Icc 1 n ∧ e ∈ Icc 1 n

instance (n : ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Cyc5Ok n v) := by
  unfold Cyc5Ok; infer_instance

/-- `v` avoids `D`. -/
def Avoids (D : Finset ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  v.1 ∉ D ∧ v.2.1 ∉ D ∧ v.2.2.1 ∉ D ∧ v.2.2.2.1 ∉ D ∧ v.2.2.2.2 ∉ D

instance (D : Finset ℕ) (v : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Avoids D v) := by
  unfold Avoids; infer_instance

/-- A valid covering certificate for `n`. -/
def Cert (n : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (∀ v ∈ L, Cyc5Ok n v) ∧
  ∀ D ∈ (Icc 1 n).powersetCard (n - (f n + 1)), ∃ v ∈ L, Avoids D v

instance (n : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Decidable (Cert n L) := by
  unfold Cert; infer_instance

theorem hasCycle_five {A : Finset ℕ} {a b c d e : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : Nat.Coprime a b) (h2 : Nat.Coprime b c) (h3 : Nat.Coprime c d)
    (h4 : Nat.Coprime d e) (h5 : Nat.Coprime e a)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) : HasCycle A 5 := by
  refine ⟨![a, b, c, d, e], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; omega)
  · intro i; fin_cases i <;> simp [ha, hb, hc, hd, he]
  · intro i
    have e0 : finRotate 5 0 = 1 := by decide
    have e1 : finRotate 5 1 = 2 := by decide
    have e2 : finRotate 5 2 = 3 := by decide
    have e3 : finRotate 5 3 = 4 := by decide
    have e4 : finRotate 5 4 = 0 := by decide
    fin_cases i
    · show Nat.Coprime (![a, b, c, d, e] 0) (![a, b, c, d, e] (finRotate 5 0))
      rw [e0]; simpa using h1
    · show Nat.Coprime (![a, b, c, d, e] 1) (![a, b, c, d, e] (finRotate 5 1))
      rw [e1]; simpa using h2
    · show Nat.Coprime (![a, b, c, d, e] 2) (![a, b, c, d, e] (finRotate 5 2))
      rw [e2]; simpa using h3
    · show Nat.Coprime (![a, b, c, d, e] 3) (![a, b, c, d, e] (finRotate 5 3))
      rw [e3]; simpa using h4
    · show Nat.Coprime (![a, b, c, d, e] 4) (![a, b, c, d, e] (finRotate 5 4))
      rw [e4]; simpa using h5

/-- A covering certificate yields a 5-cycle in every `A ⊆ [1,n]` with `|A| > f n`. -/
theorem cycle5_of_cert {n : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hL : Cert n L)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A 5 := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hBn : B.card ≤ n := by
    have := Finset.card_le_card hBI; rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  have hD : Icc 1 n \ B ∈ (Icc 1 n).powersetCard (n - (f n + 1)) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨v, hvL, hv⟩ := hL.2 _ hD
  obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, h1, h2, h3, h4, h5,
    ha, hb, hc', hd, he⟩ := hL.1 v hvL
  obtain ⟨na, nb, nc, nd, ne⟩ := hv
  have mem : ∀ x, x ∈ Icc 1 n → x ∉ Icc 1 n \ B → x ∈ A := by
    intro x hx hxD
    rw [Finset.mem_sdiff, not_and, not_not] at hxD
    exact hBA (hxD hx)
  exact hasCycle_five hab hac had hae hbc hbd hbe hcd hce hde h1 h2 h3 h4 h5
    (mem _ ha na) (mem _ hb nb) (mem _ hc' nc) (mem _ hd nd) (mem _ he ne)

/-! ### Certificates (greedy set cover, computed offline in Python) -/

def L12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 2, 3, 4, 5), (6, 7, 8, 9, 11), (1, 3, 10, 7, 12), (2, 5, 9, 10, 11), (1, 4, 9, 11, 12), (1, 5, 6, 7, 8), (3, 4, 7, 9, 10), (3, 5, 12, 11, 8), (2, 3, 5, 6, 7), (1, 3, 8, 9, 10), (1, 2, 7, 4, 11), (1, 2, 7, 4, 9), (1, 2, 3, 4, 11), (1, 2, 5, 4, 9), (1, 2, 5, 4, 11), (2, 3, 4, 5, 9), (2, 3, 4, 7, 11), (2, 3, 4, 9, 11), (2, 5, 4, 7, 9), (2, 5, 4, 7, 11)]
def L13 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 2, 3, 4, 5), (6, 7, 8, 9, 11), (1, 7, 10, 13, 12), (2, 3, 8, 9, 13), (3, 5, 6, 11, 10), (4, 5, 12, 13, 9), (1, 2, 11, 6, 13), (3, 4, 7, 12, 11), (1, 5, 8, 9, 10), (2, 5, 7, 12, 11), (3, 4, 7, 6, 13), (1, 4, 9, 10, 11), (4, 5, 8, 11, 13), (2, 3, 7, 10, 9), (1, 5, 6, 7, 8), (1, 3, 8, 11, 12), (2, 7, 4, 9, 13), (3, 5, 12, 13, 10), (1, 2, 3, 7, 8), (1, 3, 4, 9, 10), (2, 5, 6, 7, 9), (2, 5, 8, 9, 11), (3, 10, 11, 6, 13), (1, 5, 6, 11, 12), (3, 4, 5, 6, 7), (1, 2, 3, 4, 13), (1, 2, 5, 4, 13), (1, 2, 7, 4, 9), (1, 2, 7, 4, 11), (1, 2, 9, 4, 13), (2, 3, 4, 5, 9), (2, 3, 4, 9, 11), (2, 5, 4, 7, 13), (2, 7, 4, 11, 13), (2, 9, 4, 11, 13)]
def L14 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 2, 3, 4, 5), (6, 7, 8, 9, 11), (1, 7, 10, 13, 12), (2, 3, 11, 14, 13), (4, 5, 9, 14, 13), (3, 5, 12, 11, 10), (1, 3, 8, 9, 14), (1, 4, 11, 6, 13), (2, 5, 7, 10, 9), (3, 4, 7, 8, 13), (1, 2, 9, 11, 12), (1, 6, 7, 5, 14), (2, 5, 8, 11, 13), (2, 3, 4, 7, 11), (1, 2, 9, 13, 6), (3, 5, 6, 13, 8), (3, 4, 7, 9, 10), (1, 5, 8, 11, 10), (4, 7, 10, 11, 13), (3, 4, 9, 8, 11), (1, 3, 8, 7, 6), (2, 3, 4, 5, 7), (2, 3, 8, 9, 13), (1, 2, 3, 4, 11), (1, 2, 3, 4, 13), (1, 2, 5, 4, 9), (1, 2, 5, 4, 13), (1, 2, 7, 4, 9), (1, 2, 7, 4, 11), (2, 3, 4, 5, 9), (2, 5, 4, 7, 11), (2, 5, 4, 7, 13), (2, 5, 4, 9, 11), (2, 7, 4, 9, 13), (2, 9, 4, 11, 13)]
def L15 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 2, 3, 4, 5), (6, 7, 8, 9, 11), (1, 10, 13, 14, 15), (2, 3, 7, 12, 13), (4, 5, 12, 11, 15), (3, 5, 14, 9, 10), (1, 8, 9, 13, 12), (1, 2, 15, 7, 6), (3, 4, 11, 6, 13), (2, 9, 8, 11, 15), (5, 6, 7, 10, 13), (3, 4, 7, 15, 14), (1, 5, 12, 11, 14), (1, 4, 7, 9, 10), (2, 5, 12, 13, 15), (1, 3, 4, 11, 6), (2, 7, 4, 11, 13), (2, 3, 5, 6, 7), (1, 2, 5, 4, 9), (2, 7, 9, 4, 15), (1, 2, 3, 4, 9), (2, 3, 4, 9, 13), (2, 5, 4, 9, 11)]
def L16 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 2, 3, 4, 5), (6, 7, 8, 9, 11), (1, 10, 13, 14, 15), (3, 7, 12, 13, 16), (5, 12, 11, 15, 16), (2, 5, 9, 10, 13), (3, 4, 7, 15, 14), (1, 2, 9, 8, 15), (1, 4, 11, 6, 13), (3, 10, 9, 11, 14), (1, 6, 7, 5, 14), (3, 5, 6, 13, 8), (1, 4, 7, 9, 10), (2, 7, 4, 13, 15), (1, 2, 7, 8, 11), (5, 8, 15, 16, 9), (2, 3, 4, 9, 13), (2, 3, 4, 5, 7), (2, 3, 4, 11, 15), (1, 2, 5, 4, 9), (2, 5, 4, 7, 11), (2, 9, 4, 11, 13)]
def L17 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 2, 3, 4, 5), (6, 7, 8, 9, 11), (10, 13, 14, 15, 17), (1, 7, 12, 13, 16), (3, 11, 12, 17, 16), (2, 5, 9, 16, 15), (1, 3, 10, 9, 14), (4, 5, 6, 7, 17), (4, 11, 8, 13, 15), (2, 3, 7, 6, 13), (1, 8, 9, 17, 12), (5, 7, 10, 11, 14), (1, 2, 15, 11, 6), (4, 5, 9, 10, 13), (3, 7, 8, 15, 16), (4, 9, 11, 14, 17), (3, 5, 12, 13, 8), (1, 6, 13, 16, 17), (2, 7, 12, 17, 15), (1, 6, 5, 14, 15), (2, 3, 13, 16, 9), (1, 4, 11, 10, 17), (3, 5, 8, 9, 10), (4, 7, 9, 14, 15), (2, 5, 11, 14, 13), (1, 3, 10, 7, 6), (2, 3, 4, 15, 17), (6, 7, 8, 9, 17), (1, 2, 3, 4, 13), (1, 2, 5, 4, 9), (1, 2, 9, 4, 13), (2, 3, 4, 11, 15), (2, 5, 4, 7, 13), (2, 5, 4, 11, 15), (2, 7, 4, 11, 13)]

set_option maxRecDepth 100000

theorem cert12 : Cert 12 L12 := by decide +kernel
theorem cert13 : Cert 13 L13 := by decide +kernel
theorem cert14 : Cert 14 L14 := by decide +kernel
theorem cert15 : Cert 15 L15 := by decide +kernel
theorem cert16 : Cert 16 L16 := by decide +kernel
theorem cert17 : Cert 17 L17 := by decide +kernel

/-- **The main conjecture holds for all `n ≤ 17`.** -/
theorem mainConjectureUpTo_seventeen : MainConjectureUpTo 17 := by
  intro n hn A hA hc m hm hmn
  by_cases h1 : m = 1
  · subst h1; exact mainConjectureAt_one n A hA hc hmn
  · have hm2 : m = 2 := by omega
    subst hm2
    have h12 : 12 ≤ n := by omega
    show HasCycle A 5
    interval_cases n
    · exact cycle5_of_cert cert12 A hA hc
    · exact cycle5_of_cert cert13 A hA hc
    · exact cycle5_of_cert cert14 A hA hc
    · exact cycle5_of_cert cert15 A hA hc
    · exact cycle5_of_cert cert16 A hA hc
    · exact cycle5_of_cert cert17 A hA hc

end Erdos883
