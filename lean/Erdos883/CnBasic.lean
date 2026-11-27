import Erdos883.AssemblyCn
import Mathlib.Combinatorics.Hall.Finite

/-!
# C(n), agent L6: basic counting lemmas

* class finsets `evs n` (evens), `tts n` (`≡ 3 mod 6`), `ens n` (`≡ 2,4 mod 6`) in `[1,n]`, with
  their sizes;
* deficits `Dd n A = |evs n \ A|`, `Rr n A = |tts n \ A|` and the key count
  `f n < |A| → Dd + Rr + 1 ≤ |A ∩ U|`;
* `hc C u`: number of elements of `C` not coprime to `u`, and the separable pool bound
  `|C| - |C \ A| - hc C a - hc C b ≤ #{x ∈ C ∩ A : (a,x) = (x,b) = 1}`;
* sublist / drop lemmas used for rank domination.
-/

namespace Erdos883
namespace Cn

open Finset Assembly

def evs (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun x => x % 2 = 0
def tts (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun x => x % 6 = 3
def ens (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun x => x % 6 = 2 ∨ x % 6 = 4
def uns (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun x => x % 6 = 1 ∨ x % 6 = 5

theorem card_filter_Icc_eq (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((Icc 1 n).filter p).card = ((List.range' 1 n).filter (fun x => decide (p x))).length := by
  rfl

theorem range'_succ (n : ℕ) : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
  rw [List.range'_concat]; simp [Nat.add_comm]

theorem card_evs (n : ℕ) : (evs n).card = n / 2 := by
  unfold evs; rw [card_filter_Icc_eq]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_succ, List.filter_append, List.length_append, ih]
    by_cases h : (k + 1) % 2 = 0 <;> simp [h] <;> omega

theorem card_tts (n : ℕ) : (tts n).card = (n + 3) / 6 := by
  unfold tts; rw [card_filter_Icc_eq]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_succ, List.filter_append, List.length_append, ih]
    by_cases h : (k + 1) % 6 = 3 <;> simp [h] <;> omega

theorem card_ens (n : ℕ) : (ens n).card = n / 2 - n / 6 := by
  unfold ens; rw [card_filter_Icc_eq]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_succ, List.filter_append, List.length_append, ih]
    by_cases h : ((k + 1) % 6 = 2 ∨ (k + 1) % 6 = 4) <;> simp [h] <;> omega

theorem ens_subset_evs (n : ℕ) : ens n ⊆ evs n := by
  intro x hx; simp only [ens, evs, mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

theorem f_eq (n : ℕ) : f n = (evs n).card + (tts n).card := by
  rw [card_evs, card_tts]; unfold f; omega

/-- Deficit of evens. -/
def Dd (n : ℕ) (A : Finset ℕ) : ℕ := (evs n \ A).card
/-- Deficit of `T`. -/
def Rr (n : ℕ) (A : Finset ℕ) : ℕ := (tts n \ A).card

theorem card_split {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    A.card = (evs n ∩ A).card + (tts n ∩ A).card + (A.filter IsU).card := by
  have h1 : evs n ∩ A = A.filter (fun x => x % 2 = 0) := by
    ext x; simp only [evs, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨hA h', h⟩, h'⟩
  have h2 : tts n ∩ A = A.filter (fun x => x % 6 = 3) := by
    ext x; simp only [tts, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨hA h', h⟩, h'⟩
  rw [h1, h2]
  have e1 := Finset.card_filter_add_card_filter_not (s := A) (fun x => x % 2 = 0)
  have e2 := Finset.card_filter_add_card_filter_not
    (s := A.filter (fun x => ¬ x % 2 = 0)) (fun x => x % 6 = 3)
  rw [Finset.filter_filter, Finset.filter_filter] at e2
  have e3 : A.filter (fun x => ¬ x % 2 = 0 ∧ x % 6 = 3) = A.filter (fun x => x % 6 = 3) :=
    Finset.filter_congr (fun x _ => by omega)
  have e4 : A.filter (fun x => ¬ x % 2 = 0 ∧ ¬ x % 6 = 3) = A.filter IsU :=
    Finset.filter_congr (fun x _ => by unfold IsU; omega)
  rw [e3, e4] at e2
  omega

theorem card_sdiff_inter (C A : Finset ℕ) : (C \ A).card + (C ∩ A).card = C.card :=
  Finset.card_sdiff_add_card_inter C A

/-- **Key count**: `|A| > f n` forces at least `Dd + Rr + 1` units in `A`. -/
theorem key_count {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : f n < A.card) :
    Dd n A + Rr n A + 1 ≤ (A.filter IsU).card := by
  have := card_split hA
  have e1 := card_sdiff_inter (evs n) A
  have e2 := card_sdiff_inter (tts n) A
  rw [f_eq] at hc
  unfold Dd Rr
  omega

/-- Number of elements of `C` not coprime to `u`. -/
def hc (C : Finset ℕ) (u : ℕ) : ℕ := (C.filter fun x => ¬ Nat.Coprime u x).card

theorem hc_mono {C C' : Finset ℕ} (h : C ⊆ C') (u : ℕ) : hc C u ≤ hc C' u :=
  card_le_card (filter_subset_filter _ h)

/-- **Separable pool bound.** -/
theorem pool (A C : Finset ℕ) (a b : ℕ) :
    C.card - (C \ A).card - hc C a - hc C b ≤
      (C.filter fun x => x ∈ A ∧ Nat.Coprime a x ∧ Nat.Coprime x b).card := by
  have hsub : C ⊆ (C.filter fun x => x ∈ A ∧ Nat.Coprime a x ∧ Nat.Coprime x b) ∪ (C \ A) ∪
      (C.filter fun x => ¬ Nat.Coprime a x) ∪ (C.filter fun x => ¬ Nat.Coprime b x) := by
    intro x hx
    simp only [mem_union, mem_filter, mem_sdiff]
    by_cases hA : x ∈ A
    · by_cases ha : Nat.Coprime a x
      · by_cases hb : Nat.Coprime b x
        · left; left; left; exact ⟨hx, hA, ha, Nat.Coprime.symm hb⟩
        · right; exact ⟨hx, hb⟩
      · left; right; exact ⟨hx, ha⟩
    · left; left; right; exact ⟨hx, hA⟩
  have := card_le_card hsub
  have h1 := card_union_le ((C.filter fun x => x ∈ A ∧ Nat.Coprime a x ∧ Nat.Coprime x b) ∪
    (C \ A) ∪ (C.filter fun x => ¬ Nat.Coprime a x)) (C.filter fun x => ¬ Nat.Coprime b x)
  have h2 := card_union_le ((C.filter fun x => x ∈ A ∧ Nat.Coprime a x ∧ Nat.Coprime x b) ∪
    (C \ A)) (C.filter fun x => ¬ Nat.Coprime a x)
  have h3 := card_union_le (C.filter fun x => x ∈ A ∧ Nat.Coprime a x ∧ Nat.Coprime x b) (C \ A)
  unfold hc
  omega

/-! ## Sublists and drops -/

theorem mem_drop_of_le {l : List ℕ} {a a' : ℕ} {x : ℕ} (h : a ≤ a') (hx : x ∈ l.drop a') :
    x ∈ l.drop a := by
  have : l.drop a' = (l.drop a).drop (a' - a) := by
    rw [List.drop_drop]; congr 1; omega
  rw [this] at hx
  exact List.mem_of_mem_drop hx

theorem sublist_getElem_mem_drop {l l' : List ℕ} (h : List.Sublist l' l) (i : ℕ)
    (hi : i < l'.length) : l'[i] ∈ l.drop i := by
  have h1 : l'[i] ∈ l'.drop i := by
    rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
  exact (h.drop i).subset h1

/-- An element of a nodup list in `C`, coprime to `u`, exists once the list is longer than the
number of non-coprime elements of `C`. -/
theorem exists_coprime {L : List ℕ} (hnd : L.Nodup) {C : Finset ℕ} {u : ℕ}
    (hsub : ∀ x ∈ L, x ∈ C) (hlen : hc C u < L.length) : ∃ x ∈ L, Nat.Coprime u x := by
  by_contra hcon
  push Not at hcon
  have : L.toFinset ⊆ C.filter fun x => ¬ Nat.Coprime u x := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact mem_filter.2 ⟨hsub x hx, hcon x hx⟩
  have h2 := card_le_card this
  rw [List.toFinset_card_of_nodup hnd] at h2
  unfold hc at hlen
  omega

/-! ## Interleave index and Lemma G (own copies, so that this development does not import
`Erdos883.Lists`, whose `Erdos883.Good` clashes with `Erdos883.TreeCert`) -/

/-- 0-based source index of the `k`-th entry of the interleave of a sorted list of length `L`. -/
def ilIdx (L k : ℕ) : ℕ := if k % 2 = 0 then L - 1 - k / 2 else k / 2

theorem ilIdx_lt {L k : ℕ} (hk : k < L) : ilIdx L k < L := by
  unfold ilIdx; split <;> omega

/-- **Lemma G** (sorted Hall), in the form used by `AssemblyCn`. -/
theorem lemmaGStatement_cn : LemmaGStatement := by
  classical
  intro m X lam hlam hgood
  obtain ⟨x, hinj, hmem⟩ : ∃ x : Fin m → ℕ, Function.Injective x ∧ ∀ d : Fin m, x d ∈ X d := by
    refine (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun d : Fin m => X d)).mp ?_
    intro S
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · omega
    obtain ⟨i, hi⟩ : ∃ i, S.card = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    by_contra hcon
    have hall : ∀ d ∈ S, lam d ≤ i := by
      intro d hd
      have h1 := hlam d d.2
      have h2 : (X d).card ≤ (S.biUnion fun d : Fin m => X d).card :=
        card_le_card (subset_biUnion_of_mem (fun d : Fin m => X d) hd)
      omega
    have hsub : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ (range m).filter fun d => lam d ≤ i := by
      intro d hd
      simp only [mem_map, Function.Embedding.coeFn_mk] at hd
      obtain ⟨e, he, rfl⟩ := hd
      simp only [mem_filter, mem_range]
      exact ⟨e.2, hall e he⟩
    have := card_le_card hsub
    rw [card_map] at this
    have := hgood i
    omega
  refine ⟨fun d => if h : d < m then x ⟨d, h⟩ else 0, ?_, ?_⟩
  · intro d hd; simp only [hd, dite_true]; exact hmem ⟨d, hd⟩
  · intro d hd d' hd' heq
    simp only [hd, hd', dite_true] at heq
    exact congrArg Fin.val (hinj heq)

end Cn
end Erdos883
