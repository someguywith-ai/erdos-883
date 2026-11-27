import Erdos883.TreeCert4

/-!
# Lifting the statement from `n` to `n + 1` (agent L7)

`StmtAt n k`: every `A ⊆ [1,n]` with `|A| > f n` contains a `k`-cycle.

* `lift_nonunit`: if `2 ∣ n+1` or `3 ∣ n+1`, then `f (n+1) = f n + 1`, and removing `n+1` from `A`
  leaves more than `f n` elements of `[1,n]`. So `StmtAt n k → StmtAt (n+1) k`.
* `lift_prime`: if `n+1` is coprime to every `a ∈ [1,n]` (a prime `≥ 5`), then `f (n+1) = f n`.
  If `n+1 ∈ A` and only `f n` elements remain, add any missing `x ∈ [1,n]`, take a cycle there, and
  replace `x` by `n+1`, which is coprime to all other vertices. So `StmtAt n k → StmtAt (n+1) k` (`k ≥ 2`).

Hence new certificates are needed only for the new length `k = 2(n/6)+1` when `6 ∣ n`, and for
all `k` when `n` is a composite number coprime to `6`.
-/

namespace Erdos883

open Finset

def StmtAt (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → HasCycle A k

theorem fsucc1 (n : ℕ) (h6 : (n + 1) % 2 = 0 ∨ (n + 1) % 3 = 0) :
    (n + 1) / 2 + (n + 1) / 3 - (n + 1) / 6 = n / 2 + n / 3 - n / 6 + 1 := by
  generalize hm : n + 1 = m at *
  have : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> omega

theorem fsucc0 (n : ℕ) (h2 : (n + 1) % 2 = 1) (h3 : (n + 1) % 3 ≠ 0) :
    (n + 1) / 2 + (n + 1) / 3 - (n + 1) / 6 = n / 2 + n / 3 - n / 6 := by
  generalize hm : n + 1 = m at *
  have : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> omega

theorem flt (n : ℕ) (hn : 1 ≤ n) : n / 2 + n / 3 - n / 6 < n := by
  have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> omega

theorem hasCycle_mono {A B : Finset ℕ} {k : ℕ} (h : A ⊆ B) (hA : HasCycle A k) : HasCycle B k := by
  obtain ⟨c, hc, hm, hcop⟩ := hA
  exact ⟨c, hc, fun i => h (hm i), hcop⟩

theorem erase_sub_Icc {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Icc 1 (n + 1)) : A.erase (n + 1) ⊆ Icc 1 n := by
  intro x hx
  have h1 := hA (mem_of_mem_erase hx)
  have h2 := ne_of_mem_erase hx
  rw [mem_Icc] at h1 ⊢; omega

theorem lift_nonunit {n k : ℕ} (h6 : (n + 1) % 2 = 0 ∨ (n + 1) % 3 = 0) (h : StmtAt n k) :
    StmtAt (n + 1) k := by
  intro A hA hc
  have hf : f (n + 1) = f n + 1 := fsucc1 n h6
  refine hasCycle_mono (A.erase_subset (n + 1)) (h _ (erase_sub_Icc hA) ?_)
  have := Finset.pred_card_le_card_erase (s := A) (a := n + 1)
  generalize f (n + 1) = a at hf hc
  generalize f n = b at hf ⊢
  omega

theorem lift_prime {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (h2 : (n + 1) % 2 = 1) (h3 : (n + 1) % 3 ≠ 0)
    (hp : (List.range (n + 1)).all (fun a => Nat.beq a 0 || Nat.beq (Nat.gcd a (n + 1)) 1) = true)
    (h : StmtAt n k) : StmtAt (n + 1) k := by
  have hcop : ∀ a, 1 ≤ a → a ≤ n → Nat.Coprime a (n + 1) := by
    intro a ha1 han
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_eq', beq_iff_eq] at hp
    rcases hp a (by omega) with h | h
    · omega
    · exact h
  intro A hA hc
  have hf : f (n + 1) = f n := fsucc0 n h2 h3
  have hfn : f n < n := flt n hn
  rw [hf] at hc
  by_cases hpA : n + 1 ∈ A
  · have hA' := erase_sub_Icc hA
    have hcard := Finset.card_erase_of_mem hpA
    by_cases hlt : f n < (A.erase (n + 1)).card
    · exact hasCycle_mono (A.erase_subset _) (h _ hA' hlt)
    · have heq : (A.erase (n + 1)).card = f n := by omega
      obtain ⟨x, hxI, hxA⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := A.erase (n + 1)) (t := Icc 1 n) (by rw [Nat.card_Icc]; omega)
      have hB : insert x (A.erase (n + 1)) ⊆ Icc 1 n := Finset.insert_subset hxI hA'
      obtain ⟨c, hcinj, hcm, hccop⟩ :=
        h _ hB (by rw [Finset.card_insert_of_notMem hxA]; omega)
      have hxn := (mem_Icc.1 hxI).2
      refine ⟨fun i => if c i = x then n + 1 else c i, ?_, ?_, ?_⟩
      · intro i j hij
        simp only at hij
        by_cases hi : c i = x <;> by_cases hj : c j = x <;> simp only [hi, hj, ite_true, ite_false] at hij
        · exact hcinj (hi.trans hj.symm)
        · have := (mem_Icc.1 (hB (hcm j))).2; omega
        · have := (mem_Icc.1 (hB (hcm i))).2; omega
        · exact hcinj hij
      · intro i
        simp only
        split_ifs with hi
        · exact hpA
        · rcases Finset.mem_insert.1 (hcm i) with h | h
          · exact absurd h hi
          · exact mem_of_mem_erase h
      · intro i
        have hne : finRotate k i ≠ i := by
          intro he
          have hv := finRotate_val (k := k) (by omega) i
          rw [he] at hv
          have := i.isLt
          by_cases hi1 : (i : ℕ) + 1 < k
          · rw [Nat.mod_eq_of_lt hi1] at hv; omega
          · rw [show (i : ℕ) + 1 = k by omega, Nat.mod_self] at hv; omega
        have hother : ∀ j, c j ≠ x → Nat.Coprime (c j) (n + 1) := by
          intro j hj
          have := mem_Icc.1 (hB (hcm j))
          exact hcop _ this.1 this.2
        simp only
        by_cases hi : c i = x <;> by_cases hj : c (finRotate k i) = x <;>
          simp only [hi, hj, ite_true, ite_false]
        · exact absurd (hcinj (hi.trans hj.symm)) (Ne.symm hne)
        · exact (hother _ hj).symm
        · exact hother _ hi
        · exact hccop i
  · have hAn : A ⊆ Icc 1 n := by
      intro x hx
      have h1 := hA hx
      have h2 : x ≠ n + 1 := fun h => hpA (h ▸ hx)
      rw [mem_Icc] at h1 ⊢; omega
    exact h A hAn (by omega)

end Erdos883
