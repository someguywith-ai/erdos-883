import Erdos883.Sieve

/-!
# The `ω`/`W` bounds used by crit.c (agent L4)

`L i` is the `i`-th prime `≥ 5` (`L 0 = 5`), checked complete for `i < K = 12`.

* `omega5_lt_of_prod_gt`: if `n < ∏_{i<m} L i` (`m ≤ 12`) then `ω₅(u) < m` for `1 ≤ u ≤ n`.
  With `m = W(n)+1` this is crit.c's `W(n)` (`Wof`).
* `omega5_mul_lt_of_not_split`: if the first `m` primes `≥ 5` cannot be split into two parts each
  of product `≤ n` (`¬ Split n m`, decidable), then `ω₅(u v) < m` for `1 ≤ u, v ≤ n`.
  With `m = W2(n)+1` this is crit.c's `W2(n)` (`W2of`).
-/

namespace Erdos883.Sieve

open Finset

/-- The primes `≥ 5`, in increasing order (first 12). -/
def Llist : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

/-- `L i` = the `i`-th prime `≥ 5` for `i < 12`. -/
def L (i : ℕ) : ℕ := Llist.getD i 1

/-- Number of entries of `Llist` that are certified. -/
def K : ℕ := 12

theorem L_complete : ∀ i < K, ∀ p < L i, 5 ≤ p → Nat.Prime p → ∃ j < i, L j = p := by
  decide +kernel

theorem L_ge_two : ∀ i < K, 2 ≤ L i := by decide +kernel

lemma prod_primes_dvd {u : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ u) :
    (∏ p ∈ S, p) ∣ u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [prod_insert hpS]
    have hp := hS p (mem_insert_self p S)
    have ih' := ih (fun q hq => hS q (mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.coprime_prod_right_iff.2 (fun q hq => ?_)
      exact (Nat.coprime_primes hp.1 (hS q (mem_insert_of_mem hq)).1).2
        (fun h => hpS (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 ih'

lemma prod_P5_le {u : ℕ} (hu : u ≠ 0) {S : Finset ℕ} (hS : S ⊆ P5 u) : ∏ p ∈ S, p ≤ u :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (prod_primes_dvd S (fun _ hp =>
    ⟨(mem_P5.1 (hS hp)).1, (mem_P5.1 (hS hp)).2.1⟩))

/-- If `C` is a set of `m+1` primes `≥ 5` all `≤ x`, then `L m ≤ x` (`m < K`). -/
lemma L_le_of_card {C : Finset ℕ} {m x : ℕ} (hm : m < K) (hC : ∀ p ∈ C, p.Prime ∧ 5 ≤ p)
    (hx : ∀ p ∈ C, p ≤ x) (hcard : C.card = m + 1) : L m ≤ x := by
  by_contra hlt
  push Not at hlt
  have hsub : C ⊆ (range m).image L := by
    intro p hp
    obtain ⟨j, hj, hjp⟩ := L_complete m hm p (lt_of_le_of_lt (hx p hp) hlt) (hC p hp).2 (hC p hp).1
    exact mem_image.2 ⟨j, mem_range.2 hj, hjp⟩
  have := card_le_card hsub
  have := card_image_le (s := range m) (f := L)
  rw [card_range] at this
  omega

/-- **Sorting/exchange lemma.** Disjoint sets `A, B` of primes `≥ 5` with `|A ∪ B| = m ≤ K`:
the first `m` primes `≥ 5` split as `I ⊔ (range m \ I)` with `∏_I L ≤ ∏ A`, `∏_{rest} L ≤ ∏ B`. -/
theorem split_exists : ∀ m ≤ K, ∀ A B : Finset ℕ, Disjoint A B →
    (∀ p ∈ A ∪ B, p.Prime ∧ 5 ≤ p) → (A ∪ B).card = m →
    ∃ I ⊆ range m, ∏ i ∈ I, L i ≤ ∏ p ∈ A, p ∧ ∏ i ∈ range m \ I, L i ≤ ∏ p ∈ B, p := by
  intro m
  induction m with
  | zero =>
    intro _ A B _ _ hc
    have hAB : A ∪ B = ∅ := card_eq_zero.1 hc
    rw [union_eq_empty] at hAB
    refine ⟨∅, empty_subset _, ?_, ?_⟩ <;> simp [hAB.1, hAB.2]
  | succ m ih =>
    intro hm A B hdis hP hc
    have hne : (A ∪ B).Nonempty := by rw [← card_pos, hc]; omega
    set x := (A ∪ B).max' hne with hxdef
    have hxmem : x ∈ A ∪ B := max'_mem _ _
    have hxle : ∀ p ∈ A ∪ B, p ≤ x := fun p hp => le_max' _ p hp
    have hLx : L m ≤ x := L_le_of_card (by omega) hP hxle hc
    rcases mem_union.1 hxmem with hxA | hxB
    · have hxB : x ∉ B := fun h => disjoint_left.1 hdis hxA h
      have hc' : (A.erase x ∪ B).card = m := by
        have : A.erase x ∪ B = (A ∪ B).erase x := by
          ext p; simp only [mem_union, mem_erase]; constructor
          · rintro (⟨h1, h2⟩ | h); exact ⟨h1, Or.inl h2⟩; exact ⟨fun e => hxB (e ▸ h), Or.inr h⟩
          · rintro ⟨h1, h2 | h2⟩; exact Or.inl ⟨h1, h2⟩; exact Or.inr h2
        rw [this, card_erase_of_mem hxmem, hc]; rfl
      obtain ⟨I, hI, h1, h2⟩ := ih (by omega) (A.erase x) B
        (disjoint_of_subset_left (erase_subset x A) hdis)
        (fun p hp => hP p (union_subset_union (erase_subset x A) (Subset.refl B) hp)) hc'
      have hmI : m ∉ I := fun h => by have := hI h; simp at this
      refine ⟨insert m I, ?_, ?_, ?_⟩
      · intro i hi; rcases mem_insert.1 hi with h | h
        · subst h; exact mem_range.2 (Nat.lt_succ_self _)
        · exact mem_range.2 (by have := mem_range.1 (hI h); omega)
      · rw [prod_insert hmI, ← mul_prod_erase A (fun p => p) hxA]
        exact Nat.mul_le_mul hLx h1
      · have : range (m + 1) \ insert m I = range m \ I := by
          ext i; simp only [mem_sdiff, mem_range, mem_insert, not_or]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨by omega, by omega, h3⟩
        rw [this]; exact h2
    · have hxA : x ∉ A := fun h => disjoint_left.1 hdis h hxB
      have hc' : (A ∪ B.erase x).card = m := by
        have : A ∪ B.erase x = (A ∪ B).erase x := by
          ext p; simp only [mem_union, mem_erase]; constructor
          · rintro (h | ⟨h1, h2⟩); exact ⟨fun e => hxA (e ▸ h), Or.inl h⟩; exact ⟨h1, Or.inr h2⟩
          · rintro ⟨h1, h2 | h2⟩; exact Or.inl h2; exact Or.inr ⟨h1, h2⟩
        rw [this, card_erase_of_mem hxmem, hc]; rfl
      obtain ⟨I, hI, h1, h2⟩ := ih (by omega) A (B.erase x)
        (disjoint_of_subset_right (erase_subset x B) hdis)
        (fun p hp => hP p (union_subset_union (Subset.refl A) (erase_subset x B) hp)) hc'
      have hmI : m ∉ I := fun h => by have := hI h; simp at this
      refine ⟨I, fun i hi => mem_range.2 (by have := mem_range.1 (hI hi); omega), h1, ?_⟩
      have : range (m + 1) \ I = insert m (range m \ I) := by
        ext i; simp only [mem_sdiff, mem_range, mem_insert]; constructor
        · rintro ⟨h1, h2⟩
          by_cases him : i = m
          · exact Or.inl him
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (h | ⟨h1, h2⟩); subst h; exact ⟨by omega, hmI⟩; exact ⟨by omega, h2⟩
      rw [this, prod_insert (by simp), ← mul_prod_erase B (fun p => p) hxB]
      exact Nat.mul_le_mul hLx h2

/-- The first `m` primes `≥ 5` can be split into two parts each of product `≤ n`. -/
def Split (n m : ℕ) : Prop :=
  ∃ I ∈ (range m).powerset, ∏ i ∈ I, L i ≤ n ∧ ∏ i ∈ range m \ I, L i ≤ n

instance (n m : ℕ) : Decidable (Split n m) := by unfold Split; infer_instance

/-- **`W2` bound.** If the first `m ≤ 12` primes `≥ 5` admit no split into two parts of product
`≤ n`, then `ω₅(u v) < m` for all `1 ≤ u, v ≤ n`. -/
theorem omega5_mul_lt_of_not_split (n m : ℕ) (hm : m ≤ K) (hns : ¬ Split n m)
    (u v : ℕ) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : u ≤ n) (hv : v ≤ n) : omega5 (u * v) < m := by
  by_contra hge
  push Not at hge
  unfold omega5 at hge
  rw [P5_mul hu0 hv0] at hge
  set A := P5 u
  set B := P5 v \ P5 u
  have hAB : A ∪ B = P5 u ∪ P5 v := union_sdiff_self_eq_union
  rw [← hAB] at hge
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq hge
  have hdis : Disjoint (A ∩ C) (B ∩ C) :=
    disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left disjoint_sdiff)
  have hU : (A ∩ C) ∪ (B ∩ C) = C := by
    rw [← union_inter_distrib_right]; exact inter_eq_right.2 hC
  have hP : ∀ p ∈ (A ∩ C) ∪ (B ∩ C), p.Prime ∧ 5 ≤ p := by
    intro p hp
    rw [hU] at hp
    rcases mem_union.1 (hC hp) with h | h
    · exact ⟨(mem_P5.1 h).1, (mem_P5.1 h).2.2.2⟩
    · have h := (mem_sdiff.1 h).1; exact ⟨(mem_P5.1 h).1, (mem_P5.1 h).2.2.2⟩
  obtain ⟨I, hI, h1, h2⟩ := split_exists m hm (A ∩ C) (B ∩ C) hdis hP (by rw [hU, hCc])
  have hA : ∏ p ∈ A ∩ C, p ≤ n := (prod_P5_le hu0 inter_subset_left).trans hu
  have hB : ∏ p ∈ B ∩ C, p ≤ n :=
    (prod_P5_le hv0 (inter_subset_left.trans sdiff_subset)).trans hv
  exact hns ⟨I, mem_powerset.2 hI, h1.trans hA, h2.trans hB⟩

/-- **`W` bound.** If `n < ∏_{i<m} L i` (`m ≤ 12`) then `ω₅(u) < m` for `1 ≤ u ≤ n`. -/
theorem omega5_lt_of_prod_gt (n m : ℕ) (hm : m ≤ K) (hn : n < ∏ i ∈ range m, L i)
    (u : ℕ) (hu0 : u ≠ 0) (hu : u ≤ n) : omega5 u < m := by
  by_contra hge
  push Not at hge
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq hge
  have hP : ∀ p ∈ C ∪ ∅, p.Prime ∧ 5 ≤ p := by
    intro p hp
    rw [union_empty] at hp
    exact ⟨(mem_P5.1 (hC hp)).1, (mem_P5.1 (hC hp)).2.2.2⟩
  obtain ⟨I, hI, h1, h2⟩ := split_exists m hm C ∅ (disjoint_empty_right C) hP
    (by rw [union_empty, hCc])
  have hrest : range m \ I = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
    have him : i < m := mem_range.1 (mem_sdiff.1 hi).1
    have h2' : ∏ j ∈ range m \ I, L j ≤ 1 := by simpa using h2
    have : L i ∣ ∏ j ∈ range m \ I, L j := dvd_prod_of_mem L hi
    have hpos : 0 < ∏ j ∈ range m \ I, L j :=
      prod_pos (fun j hj => by
        have := L_ge_two j (by have := mem_range.1 (mem_sdiff.1 hj).1; omega); omega)
    have := Nat.le_of_dvd hpos this
    have := L_ge_two i (by omega)
    omega
  have hIeq : I = range m := by
    apply Subset.antisymm hI
    intro i hi
    by_contra hiI
    have : i ∈ range m \ I := mem_sdiff.2 ⟨hi, hiI⟩
    rw [hrest] at this; simp at this
  rw [hIeq] at h1
  have := (prod_P5_le hu0 hC).trans hu
  omega

/-! ### Example instances (crit.c: `W(140316) = 5`, `W2(140316) = 8`; both monotone in `n`) -/

theorem omega5_le_W_140316 (u : ℕ) (hu0 : u ≠ 0) (hu : u ≤ 140316) : omega5 u ≤ 5 :=
  Nat.lt_succ_iff.1 (omega5_lt_of_prod_gt 140316 6 (by decide) (by decide +kernel) u hu0 hu)

theorem omega5_mul_le_W2_140316 (u v : ℕ) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : u ≤ 140316)
    (hv : v ≤ 140316) : omega5 (u * v) ≤ 8 :=
  Nat.lt_succ_iff.1 (omega5_mul_lt_of_not_split 140316 9 (by decide) (by decide +kernel)
    u v hu0 hv0 hu hv)

end Erdos883.Sieve
