import Erdos883.Cert

namespace Erdos883

open Finset

/-! ### Splitting a branching certificate across several declarations -/

/-- Every set of at most `d` naturals misses some list in `L` entirely. -/
def Avoidable (L : List (List ℕ)) (d : ℕ) : Prop :=
  ∀ D : Finset ℕ, D.card ≤ d → ∃ c ∈ L, ∀ x ∈ c, x ∉ D

/-- Remove the lists containing `x`. -/
def fil (x : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.filter (fun c' => !(c'.contains x))

theorem avoidable_of_noHit {d : ℕ} {L : List (List ℕ)} (h : noHit d L = true) :
    Avoidable L d := noHit_sound d L h

theorem avoid_split {L : List (List ℕ)} {c : List ℕ} {d : ℕ} (hc : c ∈ L)
    (h : ∀ x ∈ c, Avoidable (fil x L) d) : Avoidable L (d + 1) := by
  intro D hD
  by_cases hcD : ∀ x ∈ c, x ∉ D
  · exact ⟨c, hc, hcD⟩
  · push Not at hcD
    obtain ⟨x, hxc, hxD⟩ := hcD
    obtain ⟨c', hc'L, hc'⟩ := h x hxc (D.erase x) (by rw [Finset.card_erase_of_mem hxD]; omega)
    unfold fil at hc'L
    rw [List.mem_filter] at hc'L
    refine ⟨c', hc'L.1, fun y hy hyD => ?_⟩
    by_cases hyx : y = x
    · subst hyx
      have h2 := hc'L.2
      have h3 : c'.contains y = true := List.contains_iff_mem.2 hy
      rw [h3] at h2
      exact absurd h2 (by decide)
    · exact hc' y hy (Finset.mem_erase.2 ⟨hyx, hyD⟩)

/-- Certificate with the hitting part given as `Avoidable` (possibly proved in pieces). -/
theorem cycle_of_avoidable {n k : ℕ} {L : List (List ℕ)} (hk : 0 < k)
    (hok : ∀ c ∈ L, CycOk n k c) (hav : Avoidable L (n - (f n + 1)))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : (Icc 1 n \ B).card ≤ n - (f n + 1) := by
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hcL, hv⟩ := hav _ hD
  have hok' := hok c hcL
  refine hasCycle_of_list hk hok' (fun x hx => ?_)
  have hxI := hok'.2.2.1 x hx
  have hxD := hv x hx
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)

end Erdos883
