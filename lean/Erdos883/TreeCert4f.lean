import Erdos883.TreeCert4c
import Erdos883.TreeCert4d

/-!
# Splitting off the top vertex (agent L7)

For `n + 1` coprime to `6` (so `f (n+1) = f n`): if `n + 1 ∉ A`, the statement at `n` applies.
Otherwise the deletion set `E = [1,n+1] \ B` avoids `n + 1`, so the certificate only has to cover
deletion sets with `n + 1` kept: root state `(b, 0, K)` with `K = 2^(n+1)` (`stmt_split`). The WLOG
(`exists_cycle_of_dc6K`) keeps `n + 1` out of `E` when no mask lists `n + 1` as a predecessor (`kOkB`).
-/

namespace Erdos883

open Finset

def kOkB (n PM K : ℕ) : Bool :=
  (List.range (n + 1)).all (fun x => (bitsL 128 (smask PM x)).all (fun y => Nat.beq y x || !tbF K y))

theorem kOk_of {n PM K : ℕ} (h : kOkB n PM K = true) {x y : ℕ} (hx : x ≤ n)
    (hy : (smask PM x).testBit y = true) (hyx : y ≠ x) : K.testBit y = false := by
  simp only [kOkB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_eq', beq_iff_eq,
    Bool.not_eq_true', tbF_eq] at h
  rcases h x (by omega) y ((bitsL_spec 128 _ (smask_lt PM x)).2 y |>.2 hy) with h | h
  · exact absurd h hyx
  · exact h

theorem exists_cycle_of_dc6K {n k PM K : ℕ} (hPM : predOk6B n PM = true) (hK : kOkB n PM K = true)
    (h : Good6 n k PM (n - (f n + 1)) 0 K) :
    ∀ (s : ℕ) (E : Finset ℕ), E ⊆ Icc 1 n → E.card ≤ n - (f n + 1) → (∀ x ∈ E, K.testBit x = false) →
      ∑ z ∈ E, psi n z = s → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ E := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro E hE hcard hEK hs
  by_cases hdc : DCm PM (fun z => (0 : ℕ).testBit z = true ∨ z ∈ E)
  · obtain ⟨c, hc, hcv⟩ := h E hcard (by simp) hEK hdc
    exact ⟨c, hc, fun x hx => (hcv x hx).2⟩
  · simp only [DCm, Nat.zero_testBit, Bool.false_eq_true, false_or, not_forall] at hdc
    obtain ⟨x, hxE, y, hyp, hyE⟩ := hdc
    have hxn : x ≤ n := (Finset.mem_Icc.1 (hE hxE)).2
    have hyx : y ≠ x := fun h => hyE (h ▸ hxE)
    have hp := pairOk_of6 hPM hxn hyp hyx
    have hyK := kOk_of hK hxn hyp hyx
    have hyE' : y ∉ E.erase x := fun h => hyE (Finset.mem_of_mem_erase h)
    set E' := insert y (E.erase x) with hE'
    have hlt := hp.lt
    have hsum : ∑ z ∈ E', psi n z < s := by
      rw [hE', Finset.sum_insert hyE', ← hs, ← Finset.sum_erase_add E (psi n) hxE]
      omega
    obtain ⟨c, hc, hcv⟩ := ih _ hsum E'
      (by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_Icc.2 ⟨hp.one_le, hp.le_n⟩
        · exact hE (Finset.mem_of_mem_erase hz))
      (by rw [Finset.card_insert_of_notMem hyE', Finset.card_erase_of_mem hxE]
          have : 0 < E.card := Finset.card_pos.2 ⟨x, hxE⟩
          omega)
      (by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hyK
        · exact hEK z (Finset.mem_of_mem_erase hz))
      rfl
    have hyc : y ∉ c := fun h => hcv y h (Finset.mem_insert_self _ _)
    by_cases hxc : x ∈ c
    · refine ⟨_, cyc_swap4 hc hxc hyc hp, fun z hz hzE => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      by_cases hwx : w = x
      · simp only [hwx, ite_true] at hzE; exact hyE hzE
      · simp only [hwx, ite_false] at hzE
        exact hcv w hw (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hwx, hzE⟩))
    · refine ⟨c, hc, fun z hz hzE => ?_⟩
      have hzx : z ≠ x := fun h => hxc (h ▸ hz)
      exact hcv z hz (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzx, hzE⟩))

theorem stmt_split {n k PM K : ℕ} (hk : 0 < k) (h2 : (n + 1) % 2 = 1) (h3 : (n + 1) % 3 ≠ 0)
    (hPM : predOk6B (n + 1) PM = true) (hKB : kOkB (n + 1) PM K = true) (hKeq : K = 2 ^ (n + 1))
    (hprev : StmtAt n k) (h : Good6 (n + 1) k PM (n + 1 - (f (n + 1) + 1)) 0 K) :
    StmtAt (n + 1) k := by
  intro A hA hc
  have hf : f (n + 1) = f n := fsucc0 n h2 h3
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f (n + 1) + 1) (by omega)
  have hBI : B ⊆ Icc 1 (n + 1) := hBA.trans hA
  by_cases hnB : n + 1 ∈ B
  · have hD : (Icc 1 (n + 1) \ B).card ≤ n + 1 - (f (n + 1) + 1) := by
      rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
    obtain ⟨c, hok, hv⟩ := exists_cycle_of_dc6K hPM hKB h _ _ Finset.sdiff_subset hD
      (by
        intro x hx
        rw [hKeq, Nat.testBit_two_pow, decide_eq_false_iff_not]
        rintro rfl
        exact (Finset.mem_sdiff.1 hx).2 hnB) rfl
    refine hasCycle_of_list hk hok (fun x hx => ?_)
    have hxI := hok.2.2.1 x hx
    have hxD := hv x hx
    rw [Finset.mem_sdiff, not_and, not_not] at hxD
    exact hBA (hxD hxI)
  · have hBn : B ⊆ Icc 1 n := by
      intro x hx
      have h1 := hBI hx
      have h2 : x ≠ n + 1 := fun h => hnB (h ▸ hx)
      rw [mem_Icc] at h1 ⊢; omega
    exact hasCycle_mono hBA (hprev B hBn (by rw [hB]; omega))

end Erdos883
