import Erdos883.AsymBoxT5

/-!
# BoxSound tail (G4), part T6: assembly tools

* `card_UT_Ak` : `k + |T_A| ≤ k' + |T_{A'}| + |X|` (the discard costs `|X|` odd vertices in total).
* `lamZ_E_ge`, `lamZ_L_ge` : capped bounds of inserted `E`-pairs (`≥ 1/2 - d_E`) and link pairs
  (`≥ 3/4 - d`).
* `grid_le` : two numbers on the `1/240` grid closer than `1/240` are ordered.
* `extrasT`, `extrasU` : `s` fresh kept `T`-vertices / units outside a strategy.
* `supTU_noins`, `supTU_ins`, `supUU_noins`, `supUU_ins` : `Supplies A m` from a kept strategy whose
  capped list is (an insertion into) a good core list.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

lemma card_UT_Ak (n : ℕ) (A : Finset ℕ) :
    (A.filter IsU).card + (A.filter IsT).card ≤
      ((Ak n A).filter IsU).card + ((Ak n A).filter IsT).card + (Xbad n (Dd n A) A).card := by
  classical
  have hd1 : Disjoint (A.filter IsU) (A.filter IsT) := by
    rw [disjoint_left]; intro y h1 h2
    exact T_ne_U (mem_filter.1 h2).2 (mem_filter.1 h1).2 rfl
  have hsub : A.filter IsU ∪ A.filter IsT ⊆
      ((Ak n A).filter IsU ∪ (Ak n A).filter IsT) ∪ Xbad n (Dd n A) A := by
    intro y hy
    by_cases hx : y ∈ Xbad n (Dd n A) A
    · exact mem_union.2 (Or.inr hx)
    · apply mem_union.2; left
      rcases mem_union.1 hy with h | h
      · exact mem_union.2 (Or.inl (mem_filter.2 ⟨mem_Ak.2 ⟨(mem_filter.1 h).1, hx⟩, (mem_filter.1 h).2⟩))
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨mem_Ak.2 ⟨(mem_filter.1 h).1, hx⟩, (mem_filter.1 h).2⟩))
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hd1] at h1
  have h2 := card_union_le (((Ak n A).filter IsU ∪ (Ak n A).filter IsT)) (Xbad n (Dd n A) A)
  have h3 := card_union_le ((Ak n A).filter IsU) ((Ak n A).filter IsT)
  omega

lemma lamZ_E_ge {dd rh t : ℚ} {b : ℕ → ℕ} {tE k : ℕ} (hk : k < tE) :
    1 / 2 - min dd 2 ≤ LamZ dd rh t b tE k := by
  unfold LamZ phiT
  rw [if_pos hk, max_eq_left (by linarith [half_le_rhoT (b k)]),
    max_eq_left (by linarith [half_le_rhoT (b (k + 1))])]
  have h1 := half_le_rhoT (b k)
  have h2 := half_le_rhoT (b (k + 1))
  nlinarith

lemma lamZ_L_ge {dd rh t : ℚ} {b : ℕ → ℕ} {tE k : ℕ} (hk : ¬ k < tE) :
    3 / 4 - dd ≤ LamZ dd rh t b tE k := by
  unfold LamZ phiX
  have h1 := half_le_rhoT (b k)
  have h2 := half_le_rhoT (b (k + 1))
  have e1 : max (rhoT (b k)) 0 = rhoT (b k) := max_eq_left (by linarith)
  have e2 : max (rhoT (b (k + 1))) 0 = rhoT (b (k + 1)) := max_eq_left (by linarith)
  rw [if_neg hk, e1, e2]
  have : (1 / 4 : ℚ) ≤ rhoT (b k) * rhoT (b (k + 1)) := by nlinarith
  have := le_max_left (3 * (rhoT (b k) * rhoT (b (k + 1))) - dd) 0
  have := le_max_right (rhoT (b k) * rhoT (b (k + 1)) - rh - t) 0
  linarith

lemma grid_le {a b : ℚ} (ha : ∃ z : ℤ, a * 240 = z) (hb : ∃ z : ℤ, b * 240 = z)
    (h : a - b < 1 / 240) : a ≤ b := by
  obtain ⟨za, hza⟩ := ha
  obtain ⟨zb, hzb⟩ := hb
  by_contra hlt
  push Not at hlt
  have : (zb : ℚ) < za := by rw [← hza, ← hzb]; linarith
  have : zb + 1 ≤ za := by exact_mod_cast this
  have : (zb : ℚ) + 1 ≤ za := by exact_mod_cast this
  linarith

lemma grid20 {a : ℚ} (h : ∃ z : ℤ, a * 20 = z) : ∃ z : ℤ, a * 240 = z := by
  obtain ⟨z, hz⟩ := h
  exact ⟨12 * z, by push_cast; rw [← hz]; ring⟩

lemma grid_one_sub {a : ℚ} (h : ∃ z : ℤ, a * 20 = z) : ∃ z : ℤ, (1 - a) * 240 = z := by
  obtain ⟨z, hz⟩ := h
  exact ⟨240 - 12 * z, by push_cast; rw [← hz]; ring⟩

/-- `s` fresh elements of a finset `V` outside `B`. -/
lemma extras {V B : Finset ℕ} {s : ℕ} (hs : s ≤ (V \ B).card) :
    ∃ x : ℕ → ℕ, (∀ i < s, x i ∈ V ∧ x i ∉ B) ∧ (∀ i < s, ∀ i' < s, x i = x i' → i = i') := by
  refine ⟨wget (V \ B) s, fun i hi => mem_sdiff.1 (wget_mem hs hi), fun i hi i' hi' h =>
    wget_inj hs hi hi' h⟩

lemma card_sdiff_ge' (V B : Finset ℕ) : V.card - B.card ≤ (V \ B).card := by
  have := card_le_card (show V ⊆ (V \ B) ∪ B from fun y hy => by
    by_cases h : y ∈ B
    · exact mem_union.2 (Or.inr h)
    · exact mem_union.2 (Or.inl (mem_sdiff.2 ⟨hy, h⟩)))
  have := card_union_le (V \ B) B
  omega

lemma card_image_range_le (f : ℕ → ℕ) (N : ℕ) : ((range N).image f).card ≤ N :=
  card_image_le.trans (by rw [card_range])

variable {I : Iv} {THR : ℚ} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

/-! ## From a kept strategy to `Supplies` -/

theorem supTU_noins (H : BCtxZ I THR mdl n A kl rh d) {m : ℕ} (S : TUStrategy (Ak n A) m)
    {t : ℚ} (hblk : (S.t : ℚ) ≤ t * (n / 6) + 1) {nd : ℚ}
    (hnd : (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd)
    (hside : (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5)
    (hcore : DGood ((n : ℚ) / 6 * nd + 21)
      ((((List.range m).map (LamZ d rh t (bTU S.t S.τ S.w) S.t) : List ℚ) : Multiset ℚ).map
        (((n : ℚ) / 6) * ·))) : Supplies A m := by
  classical
  have hc := tu_cls S
  have hblk' : (#(block S.t S.τ) : ℚ) ≤ t * (n / 6) + (1 + ((0 : ℕ) : ℚ)) := by
    have : (#(block S.t S.τ) : ℚ) ≤ S.t := by exact_mod_cast card_block_le _ _
    push_cast; linarith
  have hg := finChain H (b := bTU S.t S.τ S.w) (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2.1)
    (tu_inj S) S.t (fun k hk h => ⟨(hc k hk.le).2.2 h, (hc (k + 1) hk).2.2 (by omega)⟩)
    (block S.t S.τ) hblk' hnd hside hcore (fun _ => False) id
    (fun k hk _ => ⟨hk, rfl⟩) (fun k _ k' _ _ _ e => e) (fun k _ h => h.elim)
    (Sins := 0) (by simp) (by omega)
  exact Or.inl ⟨TUStrategy.mono (Ak_sub n A) S, _, fun _ _ => le_rfl, hg⟩

theorem supTU_ins (H : BCtxZ I THR mdl n A kl rh d) {m : ℕ} (R : TUStrategy (Ak n A) m)
    {t : ℚ} {sb : ℕ} (hblk : (R.t : ℚ) ≤ t * (n / 6) + 1 + sb) {nd : ℚ}
    (hnd : (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd)
    (hside : (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5)
    {mc : ℕ} {bo : ℕ → ℕ} {tEo : ℕ}
    (hcore : DGood ((n : ℚ) / 6 * nd + 21)
      ((((List.range mc).map (LamZ d rh t bo tEo) : List ℚ) : Multiset ℚ).map (((n : ℚ) / 6) * ·)))
    {p s : ℕ} {x : ℕ → ℕ} (hms : mc + s = m) (hp : p < mc)
    (hb : ∀ i, bTU R.t R.τ R.w i = insF bo p s x i)
    (htE1 : ∀ k < p, (k < R.t ↔ k < tEo)) (htE2 : ∀ k, p + s < k → (k < R.t ↔ k - s < tEo))
    (hins : ∀ k < m, p ≤ k → k ≤ p + s → 1 / 5 ≤ LamZ d rh t (bTU R.t R.τ R.w) R.t k)
    (hcnt : s + 1 + sb ≤ 2 * (Xbad n (Dd n A) A).card + 3) : Supplies A m := by
  classical
  have hc := tu_cls R
  have hblk' : (#(block R.t R.τ) : ℚ) ≤ t * (n / 6) + (1 + (sb : ℚ)) := by
    have : (#(block R.t R.τ) : ℚ) ≤ R.t := by exact_mod_cast card_block_le _ _
    linarith
  have hg := finIns H (b := bTU R.t R.τ R.w) (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2.1)
    (tu_inj R) R.t (fun k hk h => ⟨(hc k hk.le).2.2 h, (hc (k + 1) hk).2.2 (by omega)⟩)
    (block R.t R.τ) hblk' hnd hside hcore hms hp hb htE1 htE2 hins hcnt
  exact Or.inl ⟨TUStrategy.mono (Ak_sub n A) R, _, fun _ _ => le_rfl, hg⟩

lemma uu_hU {A : Finset ℕ} {m : ℕ} (S : UUStrategy A m) :
    ∀ k < m, uuE S.t ≤ k → IsU (bUU S.t S.u' S.τ S.w k) ∧ IsU (bUU S.t S.u' S.τ S.w (k + 1)) := by
  intro k hk h
  have hc := uu_cls S
  refine ⟨?_, (hc (k + 1) hk).2.2 (by omega) (by omega)⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have : bUU S.t S.u' S.τ S.w 0 = S.u' := by unfold bUU; rw [if_pos rfl]
    rw [this]; exact S.hu'U
  · exact (hc k hk.le).2.2 h (by omega)

theorem supUU_noins (H : BCtxZ I THR mdl n A kl rh d) {m : ℕ} (S : UUStrategy (Ak n A) m)
    {t : ℚ} (hblk : (S.t : ℚ) ≤ t * (n / 6) + 1) {nd : ℚ}
    (hnd : (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd)
    (hside : (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5)
    (hcore : DGood ((n : ℚ) / 6 * nd + 21)
      ((((List.range m).map (LamZ d rh t (bUU S.t S.u' S.τ S.w) (uuE S.t)) : List ℚ) :
        Multiset ℚ).map (((n : ℚ) / 6) * ·))) : Supplies A m := by
  classical
  have hc := uu_cls S
  have hblk' : (#(block S.t S.τ) : ℚ) ≤ t * (n / 6) + (1 + ((0 : ℕ) : ℚ)) := by
    have : (#(block S.t S.τ) : ℚ) ≤ S.t := by exact_mod_cast card_block_le _ _
    push_cast; linarith
  have hg := finChain H (b := bUU S.t S.u' S.τ S.w) (fun i hi => (hc i hi).1)
    (fun i hi => (hc i hi).2.1) (uu_inj S) (uuE S.t) (uu_hU S)
    (block S.t S.τ) hblk' hnd hside hcore (fun _ => False) id
    (fun k hk _ => ⟨hk, rfl⟩) (fun k _ k' _ _ _ e => e) (fun k _ h => h.elim)
    (Sins := 0) (by simp) (by omega)
  exact Or.inr ⟨UUStrategy.mono (Ak_sub n A) S, _, fun _ _ => le_rfl, hg⟩

theorem supUU_ins (H : BCtxZ I THR mdl n A kl rh d) {m : ℕ} (R : UUStrategy (Ak n A) m)
    {t : ℚ} {sb : ℕ} (hblk : (R.t : ℚ) ≤ t * (n / 6) + 1 + sb) {nd : ℚ}
    (hnd : (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd)
    (hside : (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5)
    {mc : ℕ} {bo : ℕ → ℕ} {tEo : ℕ}
    (hcore : DGood ((n : ℚ) / 6 * nd + 21)
      ((((List.range mc).map (LamZ d rh t bo tEo) : List ℚ) : Multiset ℚ).map (((n : ℚ) / 6) * ·)))
    {p s : ℕ} {x : ℕ → ℕ} (hms : mc + s = m) (hp : p < mc)
    (hb : ∀ i, bUU R.t R.u' R.τ R.w i = insF bo p s x i)
    (htE1 : ∀ k < p, (k < uuE R.t ↔ k < tEo))
    (htE2 : ∀ k, p + s < k → (k < uuE R.t ↔ k - s < tEo))
    (hins : ∀ k < m, p ≤ k → k ≤ p + s → 1 / 5 ≤ LamZ d rh t (bUU R.t R.u' R.τ R.w) (uuE R.t) k)
    (hcnt : s + 1 + sb ≤ 2 * (Xbad n (Dd n A) A).card + 3) : Supplies A m := by
  classical
  have hc := uu_cls R
  have hblk' : (#(block R.t R.τ) : ℚ) ≤ t * (n / 6) + (1 + (sb : ℚ)) := by
    have : (#(block R.t R.τ) : ℚ) ≤ R.t := by exact_mod_cast card_block_le _ _
    linarith
  have hg := finIns H (b := bUU R.t R.u' R.τ R.w) (fun i hi => (hc i hi).1)
    (fun i hi => (hc i hi).2.1) (uu_inj R) (uuE R.t) (uu_hU R)
    (block R.t R.τ) hblk' hnd hside hcore hms hp hb htE1 htE2 hins hcnt
  exact Or.inr ⟨UUStrategy.mono (Ak_sub n A) R, _, fun _ _ => le_rfl, hg⟩

end Erdos883.AsymBoxG
