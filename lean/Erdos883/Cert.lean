import Erdos883.TheoremP

/-!
# Generic covering certificates for `C_k` (list format)

`CertK n k L` says: every entry of `L` is a `k`-cycle of `G([1,n])` (a duplicate-free list of
length `k` in `[1,n]`, cyclically coprime), and every `D ⊆ [1,n]` with `|D| = n - f n - 1`
is disjoint from some entry. Then every `A ⊆ [1,n]` with `|A| > f n` contains `C_k`.
Certificates are checked with `decide +kernel`.
-/

namespace Erdos883

open Finset

def CycOk (n k : ℕ) (c : List ℕ) : Prop :=
  c.length = k ∧ c.Nodup ∧ (∀ x ∈ c, x ∈ Icc 1 n) ∧
    ∀ i < k, Nat.Coprime (c.getD i 0) (c.getD ((i + 1) % k) 0)

instance (n k : ℕ) (c : List ℕ) : Decidable (CycOk n k c) := by
  unfold CycOk; infer_instance

def CertK (n k : ℕ) (L : List (List ℕ)) : Prop :=
  (∀ c ∈ L, CycOk n k c) ∧
  ∀ D ∈ (Icc 1 n).powersetCard (n - (f n + 1)), ∃ c ∈ L, ∀ x ∈ c, x ∉ D

instance (n k : ℕ) (L : List (List ℕ)) : Decidable (CertK n k L) := by
  unfold CertK; infer_instance

theorem finRotate_val {k : ℕ} (hk : 0 < k) (i : Fin k) :
    ((finRotate k i : Fin k) : ℕ) = (i + 1) % k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have : (i : ℕ) < k' := Fin.val_lt_last h
    rw [Nat.mod_eq_of_lt (by omega)]

theorem hasCycle_of_list {A : Finset ℕ} {n k : ℕ} {c : List ℕ} (hk : 0 < k)
    (hc : CycOk n k c) (hA : ∀ x ∈ c, x ∈ A) : HasCycle A k := by
  obtain ⟨hlen, hnd, -, hcop⟩ := hc
  refine ⟨fun i => c.getD i 0, ?_, ?_, ?_⟩
  · intro i j hij
    have hi : (i : ℕ) < c.length := by omega
    have hj : (j : ℕ) < c.length := by omega
    simp only at hij
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hnd.getElem_inj_iff] at hij
    exact Fin.ext hij
  · intro i
    have hi : (i : ℕ) < c.length := by omega
    simp only
    rw [List.getD_eq_getElem _ _ hi]
    exact hA _ (List.getElem_mem hi)
  · intro i
    simp only
    rw [finRotate_val hk]
    exact hcop i i.isLt

theorem cycle_of_certK {n k : ℕ} {L : List (List ℕ)} (hk : 0 < k) (hL : CertK n k L)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : Icc 1 n \ B ∈ (Icc 1 n).powersetCard (n - (f n + 1)) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hcL, hv⟩ := hL.2 _ hD
  have hok := hL.1 c hcL
  refine hasCycle_of_list hk hok (fun x hx => ?_)
  have hxI := hok.2.2.1 x hx
  have hxD := hv x hx
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)


/-! ### Branching certificates (memory-light): no `d`-set hits every cycle of `L` -/

/-- `noHit d L = true` certifies that no set of at most `d` naturals meets every list in `L`:
branch on which element of the first list is hit. -/
def noHit : ℕ → List (List ℕ) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | d + 1, c :: L => c.all (fun x => noHit d ((c :: L).filter (fun c' => !(c'.contains x))))

theorem noHit_sound : ∀ (d : ℕ) (L : List (List ℕ)), noHit d L = true →
    ∀ D : Finset ℕ, D.card ≤ d → ∃ c ∈ L, ∀ x ∈ c, x ∉ D
  | _, [], h => by simp [noHit] at h
  | 0, c :: L, _ => fun D hD => by
      have hD0 : D = ∅ := Finset.card_eq_zero.1 (by omega)
      exact ⟨c, by simp, fun x _ hx => by simp [hD0] at hx⟩
  | d + 1, c :: L, h => fun D hD => by
      by_cases hc : ∀ x ∈ c, x ∉ D
      · exact ⟨c, by simp, hc⟩
      · push Not at hc
        obtain ⟨x, hxc, hxD⟩ := hc
        simp only [noHit, List.all_eq_true] at h
        have h' := h x hxc
        obtain ⟨c', hc'L, hc'⟩ := noHit_sound d _ h' (D.erase x)
          (by rw [Finset.card_erase_of_mem hxD]; omega)
        rw [List.mem_filter] at hc'L
        refine ⟨c', hc'L.1, fun y hy hyD => ?_⟩
        by_cases hyx : y = x
        · subst hyx
          have h2 := hc'L.2
          have h3 : c'.contains y = true := List.contains_iff_mem.2 hy
          rw [h3] at h2
          exact absurd h2 (by decide)
        · exact hc' y hy (Finset.mem_erase.2 ⟨hyx, hyD⟩)

def CertB (n k : ℕ) (L : List (List ℕ)) : Prop :=
  (∀ c ∈ L, CycOk n k c) ∧ noHit (n - (f n + 1)) L = true

instance (n k : ℕ) (L : List (List ℕ)) : Decidable (CertB n k L) := by
  unfold CertB; infer_instance

theorem cycle_of_certB {n k : ℕ} {L : List (List ℕ)} (hk : 0 < k) (hL : CertB n k L)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : (Icc 1 n \ B).card ≤ n - (f n + 1) := by
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hcL, hv⟩ := noHit_sound _ L hL.2 _ hD
  have hok := hL.1 c hcL
  refine hasCycle_of_list hk hok (fun x hx => ?_)
  have hxI := hok.2.2.1 x hx
  have hxD := hv x hx
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)


end Erdos883
