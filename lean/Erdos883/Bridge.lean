import Erdos883.LemmaG
import Erdos883.AssemblyCn

/-!
# Bridge: L1's Lemma G discharges L3's `LemmaGStatement` hypothesis
-/

namespace Erdos883
namespace Assembly

open Finset

theorem lemmaGStatement_holds : LemmaGStatement := by
  classical
  intro m X lam hlam hgood
  -- apply L1's Lemma G over ι = Fin m, α = ℤ
  obtain ⟨x, hinj, hmem⟩ := Erdos883.lemmaG (α := ℤ) (fun d : Fin m => X d)
    (fun d : Fin m => (lam d : ℤ)) (fun d => by exact_mod_cast hlam d d.2) (by
      intro i
      rw [Multiset.filter_map, Multiset.card_map]
      have h := hgood i
      refine le_trans (le_of_eq ?_) h
      change (Finset.univ.filter fun d : Fin m => ((lam d : ℤ) < (i : ℤ) + 1 + 0)).card = _
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
      congr 1
      ext d
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩; exact ⟨e.2, by omega⟩
      · rintro ⟨hd, hv⟩; exact ⟨⟨d, hd⟩, by simp; omega, rfl⟩)
  refine ⟨fun d => if h : d < m then x ⟨d, h⟩ else 0, ?_, ?_⟩
  · intro d hd; simp [hd]; exact hmem ⟨d, hd⟩
  · intro d hd d' hd' heq
    simp only [hd, hd', dite_true] at heq
    exact congrArg Fin.val (hinj heq)

/-- The main conjecture follows from the computational supply condition alone
(Lemma G now proved, not assumed). -/
theorem mainConjecture_of_supplies' (h : ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
    f n < A.card → ∀ m : ℕ, 1 ≤ m → m ≤ n / 6 → Supplies A m) : MainConjecture :=
  mainConjecture_of_supplies lemmaGStatement_holds h

end Assembly
end Erdos883
