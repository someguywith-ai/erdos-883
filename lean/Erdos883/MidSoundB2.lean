import Erdos883.MidSoundB1

/-!
# Mid-range box soundness (F6), part B2: certificate cores for the box shapes

* `core_BF1` : shape B + F with the bridge window holding up to `L q + 1` elements (`M_b ≥ 3`,
  `cell_bridge2`): the box's real bridge may exceed the model window by one element.
* `core_TF` : the real list is only the framed `T`-part (real `j = 1` (TU) / `j = 2` (UU)),
  compared with the full two-segment model.
* `dgood_mono` : `DGood` passes to sub-multisets.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Asym.Box Erdos883.Mid Erdos883.Cell Erdos883.Assembly

lemma dgood_mono {Δ : ℚ} {Λ Λ' : Multiset ℚ} (h : DGood Δ Λ) (hle : Λ' ≤ Λ) : DGood Δ Λ' := by
  intro i
  exact le_trans (Multiset.card_le_card (Multiset.filter_le_filter _ hle)) (h i)

section core

variable {φB φT : ℚ → ℚ → ℚ}
  (hφB : ∀ a a' b b', a ≤ a' → b ≤ b' → φB a b ≤ φB a' b') (hsB : ∀ a b, φB a b = φB b a)
  (hφT : ∀ a a' b b', a ≤ a' → b ≤ b' → φT a b ≤ φT a' b') (hsT : ∀ a b, φT a b = φT b a)
  {GB GT : ℚ → ℚ} (hGB : Monotone GB) (hGT : Monotone GT)
  {q wB wT LB LT : ℚ} {Mb Mt NB NT : ℕ} (hq : 0 < q) (hwB : 1 ≤ wB * q) (hwT : 1 ≤ wT * q)
  (hMb : 3 ≤ Mb) (hMt : 2 ≤ Mt) (hLB : (Mb : ℚ) * wB = LB) (hLT : (Mt : ℚ) * wT = LT)

include hφB hsB hφT hsT hGB hGT hq hwB hwT hMb hMt hLB hLT in
/-- **Shape B + F**, bridge window with up to `L q + 1` elements (`M_b ≥ 3`). -/
theorem core_BF1 (hNB2 : 2 ≤ NB) (hNB : (NB : ℚ) ≤ LB * q + 1) (hNT1 : 1 ≤ NT)
    (hNT : (NT : ℚ) ≤ LT * q + 1)
    (xB : ℕ → ℚ) (hxB : ∀ r : ℕ, r < NB → GB (LB - ((NB : ℚ) - 1 - r) / q) ≤ xB r)
    (xT : ℕ → ℚ) (hxT : ∀ r : ℕ, r < NT → GT (LT - ((NT : ℚ) - 1 - r) / q) ≤ xT r)
    {u rs a a' e e' : ℚ} (hu : rs ≤ u) (ha : a' ≤ a) (he : e' ≤ e) (o : Bool)
    {D uw err need : ℚ} (hD : 2 * wB + wT ≤ D) (hqu : 1 ≤ q * uw) (herr : 0 ≤ err)
    (hslack : need ≤ slackPv K0 ⟨(psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst,
      (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.snd, D⟩ uw err) :
    DGood (q * need + err + 21)
      ((((framedLBs φB u xB (NB - 1) (xB (NB - 1)) : List ℚ) : Multiset ℚ) +
        ((realT φT a xT NT e o : List ℚ) : Multiset ℚ)).map (q * ·)) := by
  have hMb1 : 1 ≤ Mb - 1 := by omega
  have key := built_dgood ⟨(psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst,
      (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.snd, D⟩ (E := 1) hq hqu herr hslack
    ((((framedLBs φB u xB (NB - 1) (xB (NB - 1)) : List ℚ) : Multiset ℚ) +
        ((realT φT a xT NT e o : List ℚ) : Multiset ℚ))) ?_ ?_
  · rwa [show q * need + err + 22 - 1 = q * need + err + 21 by ring] at key
  · intro v
    show ((cntLe _ v : ℕ) : ℚ) ≤ _
    rw [cntLe_add]
    unfold psBF
    rw [bBound_two wB wT φB φT GB GT rs _ _ _ hMb1 (by omega) o D q 1 v]
    have hB := (cell_bridge2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB2 hNB xB hxB
      hu v).1.le
    have hT : (cntLe ((realT φT a xT NT e o : List ℚ) : Multiset ℚ) v : ℚ) <
        q * wT * selCount φT GT wT Mt v + runCount φT GT wT Mt v + q * (LT - Mt * wT) + q * wT + 1 +
        ((if φT (if o then e' else a') (cellVal GT wT (ilIdx Mt 0)) ≤ v then 1 else 0 : ℕ) +
          (if φT (cellVal GT wT (ilIdx Mt (Mt - 1))) (if o then a' else e') ≤ v then 1 else 0 : ℕ)
            : ℕ) := by
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT ha he v).1
      · simp only [if_true]
        exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT he ha v).1
    rw [hLB] at hB
    rw [hLT] at hT
    have hDq := mul_le_mul_of_nonneg_left hD hq.le
    push_cast at hB hT ⊢
    nlinarith
  · intro lam hlam
    rcases Multiset.mem_add.1 hlam with h | h
    · obtain ⟨mu, hmu, hle⟩ := (cell_bridge2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB2 hNB
        xB hxB hu 0).2 lam (Multiset.mem_coe.1 h)
      obtain ⟨it, hit, hit1⟩ := mem_seg_fst (f := 0) (w := wB) (o := false) hMb1 hmu
      refine ⟨it, ?_, hit1 ▸ hle⟩
      show it ∈ (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst
      unfold psBF
      rw [List.map_append]
      exact List.mem_append_left _ hit
    · have hdomT : ∃ mu ∈ framedLBs φT (if o then e' else a') (cellVal GT wT) Mt
          (if o then a' else e'), mu ≤ lam := by
        unfold realT at h
        cases o
        · simp only [Bool.false_eq_true, if_false] at h ⊢
          exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT ha he
            0).2 lam (Multiset.mem_coe.1 h)
        · simp only [if_true] at h ⊢
          exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT he ha
            0).2 lam (Multiset.mem_coe.1 h)
      obtain ⟨mu, hmu, hle⟩ := hdomT
      obtain ⟨it, hit, hit1⟩ := mem_seg_fst (f := 1) (w := wT) (o := o) (by omega) hmu
      refine ⟨it, ?_, hit1 ▸ hle⟩
      show it ∈ (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst
      unfold psBF
      rw [List.map_append]
      exact List.mem_append_right _ hit

omit hφB hsB hGB hLB in
include hφT hsT hGT hq hwB hwT hMb hMt hLT in
/-- **Shape F alone against the two-segment model** (real `j = 1` for TU, `j = 2` for UU: the
real list is the framed `T`-part only). -/
theorem core_TF (hNT1 : 1 ≤ NT) (hNT : (NT : ℚ) ≤ LT * q + 1)
    (xT : ℕ → ℚ) (hxT : ∀ r : ℕ, r < NT → GT (LT - ((NT : ℚ) - 1 - r) / q) ≤ xT r)
    {rs a a' e e' : ℚ} (ha : a' ≤ a) (he : e' ≤ e) (o : Bool)
    {D uw err need : ℚ} (hD : 2 * wB + wT ≤ D) (hqu : 1 ≤ q * uw) (herr : 0 ≤ err)
    (hslack : need ≤ slackPv K0 ⟨(psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst,
      (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.snd, D⟩ uw err) :
    DGood (q * need + err + 21)
      (((realT φT a xT NT e o : List ℚ) : Multiset ℚ).map (q * ·)) := by
  have hMb1 : 1 ≤ Mb - 1 := by omega
  have key := built_dgood ⟨(psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst,
      (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.snd, D⟩ (E := 1) hq hqu herr hslack
    ((realT φT a xT NT e o : List ℚ) : Multiset ℚ) ?_ ?_
  · rwa [show q * need + err + 22 - 1 = q * need + err + 21 by ring] at key
  · intro v
    show ((cntLe _ v : ℕ) : ℚ) ≤ _
    unfold psBF
    rw [bBound_two wB wT φB φT GB GT rs _ _ _ hMb1 (by omega) o D q 1 v]
    have hT : (cntLe ((realT φT a xT NT e o : List ℚ) : Multiset ℚ) v : ℚ) <
        q * wT * selCount φT GT wT Mt v + runCount φT GT wT Mt v + q * (LT - Mt * wT) + q * wT + 1 +
        ((if φT (if o then e' else a') (cellVal GT wT (ilIdx Mt 0)) ≤ v then 1 else 0 : ℕ) +
          (if φT (cellVal GT wT (ilIdx Mt (Mt - 1))) (if o then a' else e') ≤ v then 1 else 0 : ℕ)
            : ℕ) := by
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT ha he v).1
      · simp only [if_true]
        exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT he ha v).1
    rw [hLT] at hT
    have hwB0 : 0 ≤ wB := by
      by_contra h; push Not at h; nlinarith
    have hDq := mul_le_mul_of_nonneg_left hD hq.le
    have h1 : (0 : ℚ) ≤ q * (wB * selCount φB GB wB (Mb - 1) v) := by positivity
    have h2 : (0 : ℚ) ≤ ((if φB rs (cellVal GB wB (ilIdx (Mb - 1) 0)) ≤ v then 1 else 0 : ℕ) : ℚ) +
        ((if φB (cellVal GB wB (ilIdx (Mb - 1) (Mb - 1 - 1)))
          (cellVal GB wB (Mb - 1)) ≤ v then 1 else 0 : ℕ) : ℚ) := by
      positivity
    have h3 : (0 : ℚ) ≤ (runCount φB GB wB (Mb - 1) v : ℚ) := by positivity
    push_cast at hT h2 ⊢
    nlinarith
  · intro lam hlam
    have hdomT : ∃ mu ∈ framedLBs φT (if o then e' else a') (cellVal GT wT) Mt
        (if o then a' else e'), mu ≤ lam := by
      unfold realT at hlam
      cases o
      · simp only [Bool.false_eq_true, if_false] at hlam ⊢
        exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT ha he
          0).2 lam (Multiset.mem_coe.1 hlam)
      · simp only [if_true] at hlam ⊢
        exact (cell_framed2 GT φT hGT hφT hsT hq hwT hMt (le_of_eq hLT) hNT1 hNT xT hxT he ha
          0).2 lam (Multiset.mem_coe.1 hlam)
    obtain ⟨mu, hmu, hle⟩ := hdomT
    obtain ⟨it, hit, hit1⟩ := mem_seg_fst (f := 1) (w := wT) (o := o) (by omega) hmu
    refine ⟨it, ?_, hit1 ▸ hle⟩
    show it ∈ (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst
    unfold psBF
    rw [List.map_append]
    exact List.mem_append_right _ hit

end core

end Erdos883.MidSound
