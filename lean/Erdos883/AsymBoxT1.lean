import Erdos883.AsymBoxZ2
import Erdos883.AsymZ2StripBase

/-!
# BoxSound tail (G4), part T1: the kept set, anchored windows, and the generic finish

* `Ak n A = A ∖ Xbad n D A` : the kept set (G3's adaptive discard).
* `kept_H1` : (H1) for a window of the kept class `(A' ∩ P) ∖ F`, anchored at the **original**
  position `(lo + l) q ≤ |A ∩ P| - |F|` (rank offset: the discarded vertices lie below).
* `demand_boxZ` : real demand bound with block slack `s` (`|blk| ≤ t q + s`).
* `LamZ` : capped (`ρ̃`) pair bounds of a socket sequence.
* `finChain` : **generic finish**. A socket chain in the kept set whose capped bounds are, off a set
  of inserted positions, an injective image of a core list that is `(q·nd + 21)`-good, with
  inserted bounds `≥ 1/5`, gives a good list of real demand sizes; the tail (sockets with
  `ρ₅ < 1/2`) is handled by `tail_good`, the counts by `|kept low| + |X| ≤ Rcnt(1/2) ≤ cR n`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

/-- The kept set. -/
def Ak (n : ℕ) (A : Finset ℕ) : Finset ℕ := A \ Xbad n (Dd n A) A

lemma Ak_sub (n : ℕ) (A : Finset ℕ) : Ak n A ⊆ A := sdiff_subset

lemma mem_Ak {n : ℕ} {A : Finset ℕ} {y : ℕ} : y ∈ Ak n A ↔ y ∈ A ∧ y ∉ Xbad n (Dd n A) A :=
  mem_sdiff

/-- A vertex of `A` with `ρ₅ ≥ 1/2` is kept. -/
lemma mem_Ak_of_half {n : ℕ} {A : Finset ℕ} {y : ℕ} (hy : y ∈ A) (h : 1 / 2 ≤ rho5 y) :
    y ∈ Ak n A := by
  rw [mem_Ak]
  refine ⟨hy, fun hx => ?_⟩
  have := (mem_filter.1 hx).2.2.1
  linarith

/-- Capped pair bound of a socket sequence. -/
def LamZ (dd rh t : ℚ) (b : ℕ → ℕ) (tE : ℕ) (k : ℕ) : ℚ :=
  if k < tE then phiT (min dd 2) (rhoT (b k)) (rhoT (b (k + 1)))
  else phiX dd rh t (rhoT (b k)) (rhoT (b (k + 1)))

lemma zwinT_eq_wget (S : Finset ℕ) (K k : ℕ) : zwinT S K k = rhoT (wget S K k) := rfl

/-! ## Anchored windows of the kept set -/

theorem kept_H1 {n : ℕ} {A V F : Finset ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hPo : ∀ y, P y → IsT y ∨ IsU y) (hV : A.filter P ⊆ V) {K : ℕ}
    (hK : K ≤ (((Ak n A).filter P) \ F).card)
    {q lo l : ℚ} {Q : ℚ → ℚ} (hQ : QValidV V q Q rhoT) (hq : 0 < q)
    (hpos : (lo + l) * q ≤ ((A.filter P).card : ℚ) - F.card) :
    ∀ r < K, (fun s => Q (lo + s)) (l - ((K : ℚ) - 1 - r) / q) ≤
      zwinT (((Ak n A).filter P) \ F) K r := by
  classical
  intro r hr
  set X := Xbad n (Dd n A) A with hX
  set S' := (Ak n A).filter P with hS'
  set X0 := (A.filter P).filter (· ∈ X) with hX0
  have hlen : r < (win (S' \ F) K).length := by rw [length_win _ hK]; exact hr
  rw [zwinT_eq r hlen]
  set y := (win (S' \ F) K)[r] with hy
  have hyS : y ∈ S' \ F := win_getElem_mem r hlen
  have hyS' : y ∈ S' := (mem_sdiff.1 hyS).1
  have hyA : y ∈ Ak n A ∧ P y := mem_filter.1 hyS'
  have hS'sub : S' ⊆ A.filter P := by
    intro z hz
    have := mem_filter.1 hz
    exact mem_filter.2 ⟨Ak_sub n A this.1, this.2⟩
  have h1 := win_rank_forced (S := S') (V := S') (F := F) subset_rfl hK r hlen
  have hdis : Disjoint S' X0 := by
    rw [disjoint_left]
    intro z hz hz0
    have h1 := (mem_Ak.1 (mem_filter.1 hz).1).2
    exact h1 (mem_filter.1 hz0).2
  have hbelow : ∀ x ∈ X0, key x ≤ key y := by
    intro x hx
    have hxX := (mem_filter.1 hx).2
    exact key_le_of_rho_lt (Xbad_below hxX (mem_Ak.1 hyA.1).1 (mem_Ak.1 hyA.1).2 (hPo y hyA.2))
  have h2 := rk_offset (hS'sub.trans hV) ((filter_subset _ _).trans hV) hdis hbelow
  have hc : S'.card + X0.card = (A.filter P).card := by
    have e1 : S' = (A.filter P).filter (fun z => ¬ z ∈ X) := by
      ext z
      simp only [hS', mem_filter, mem_Ak]
      tauto
    rw [e1, hX0, add_comm]
    exact card_filter_add_card_filter_not _
  have hc' : (S'.card : ℚ) + X0.card = (A.filter P).card := by exact_mod_cast hc
  have h2' : (rkρ S' y : ℚ) + X0.card ≤ rkρ V y := by exact_mod_cast h2
  refine hQ y (hV (hS'sub hyS')) _ ?_
  rw [add_mul, sub_mul, div_mul_cancel₀ _ hq.ne']
  linarith

/-! ## Real demand bound with block slack -/

variable {I : Iv} {THR : ℚ} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

namespace BCtxZ

lemma hq (H : BCtxZ I THR mdl n A kl rh d) : (0 : ℚ) < n / 6 := by
  have h := H.hnP
  have : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  positivity

lemma hn0 (H : BCtxZ I THR mdl n A kl rh d) : 0 < n := by have := H.hnP; omega

end BCtxZ

theorem demand_boxZ (H : BCtxZ I THR mdl n A kl rh d) (t s : ℚ) (hs : 0 ≤ s) (b : ℕ → ℕ)
    (tE : ℕ) (blk : Finset ℕ) (hblk : (#blk : ℚ) ≤ t * (n / 6) + s) (dd : ℕ)
    (hbA : b dd ∈ A ∧ b (dd + 1) ∈ A)
    (hodd : (IsT (b dd) ∨ IsU (b dd)) ∧ (IsT (b (dd + 1)) ∨ IsU (b (dd + 1))))
    (hU : tE ≤ dd → IsU (b dd) ∧ IsU (b (dd + 1))) :
    (n / 6 : ℚ) * (if dd < tE then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiX d rh t (rho5 (b dd)) (rho5 (b (dd + 1)))) - (I.e + s) ≤
        #(demand A b tE blk dd) := by
  have hDE : (#(ens n \ A) : ℚ) ≤ d * (n / 6) :=
    le_trans (by exact_mod_cast card_ens_sdiff_le n A) H.hD
  have hD' : (Dd n A : ℚ) ≤ (d + 0) * (n / 6) := by rw [add_zero]; exact H.hD
  have h := demand_lb_e H.hC H.hn b tE blk H.hA hDE hD' H.hrh hblk hs dd hbA hodd hU
  refine le_trans ?_ h
  have ha := rho5_nonneg (b dd)
  have hb := rho5_nonneg (b (dd + 1))
  have hq := H.hq
  unfold realLBe connLB linkLB
  split_ifs
  · rw [phiT_of_nonneg ha hb]; linarith
  · unfold phiX
    rw [max_eq_left ha, max_eq_left hb, sub_zero, max_comm, max_comm (_ - rh - t)]
    linarith

/-! ## The generic finish -/

lemma lamZ_eq_rho {dd rh t : ℚ} {b : ℕ → ℕ} {tE k : ℕ} (h : ¬ TailD b k) :
    LamZ dd rh t b tE k = (if k < tE then phiT (min dd 2) (rho5 (b k)) (rho5 (b (k + 1)))
      else phiX dd rh t (rho5 (b k)) (rho5 (b (k + 1)))) := by
  unfold TailD at h
  push Not at h
  unfold LamZ
  rw [rhoT_eq h.1, rhoT_eq h.2]

set_option maxHeartbeats 4000000 in
/-- **Generic finish** for a chain in the kept set. -/
theorem finChain (H : BCtxZ I THR mdl n A kl rh d) {m : ℕ} {b : ℕ → ℕ}
    (hbA : ∀ i ≤ m, b i ∈ Ak n A) (hcls : ∀ i ≤ m, IsT (b i) ∨ IsU (b i))
    (hinj : ∀ i ≤ m, ∀ i' ≤ m, b i = b i' → i = i')
    (tE : ℕ) (hU : ∀ k < m, tE ≤ k → IsU (b k) ∧ IsU (b (k + 1)))
    (blk : Finset ℕ) {t : ℚ} {sb : ℕ} (hblk : (#blk : ℚ) ≤ t * (n / 6) + (1 + sb))
    {mc : ℕ} {c : ℕ → ℚ} {nd : ℚ} (hnd : (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd)
    (hside : (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5)
    (hcore : DGood ((n : ℚ) / 6 * nd + 21)
      ((((List.range mc).map c : List ℚ) : Multiset ℚ).map (((n : ℚ) / 6) * ·)))
    (Ins : ℕ → Prop) [DecidablePred Ins] (g : ℕ → ℕ)
    (hg : ∀ k < m, ¬ Ins k → g k < mc ∧ LamZ d rh t b tE k = c (g k))
    (hginj : ∀ k < m, ∀ k' < m, ¬ Ins k → ¬ Ins k' → g k = g k' → k = k')
    (hins : ∀ k < m, Ins k → 1 / 5 ≤ LamZ d rh t b tE k)
    {Sins : ℕ} (hSins : ((range m).filter Ins).card ≤ Sins)
    (hcnt : Sins + sb ≤ 2 * (Xbad n (Dd n A) A).card + 3) :
    GoodList m (fun k => (demand A b tE blk k).card) := by
  classical
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hq : 0 < q := H.hq
  have hn0 := H.hn0
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
  have hA := H.hA
  set X := Xbad n (Dd n A) A with hXdef
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  set σ : ℚ := I.e + (1 + sb) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hbA' : ∀ i ≤ m, b i ∈ A := fun i hi => Ak_sub n A (hbA i hi)
  have hB : Sockets n m b := ⟨fun i hi => hA (hbA' i hi), hcls, hinj⟩
  have hused : ∀ i ≤ m, rho5 (b i) < 1 / 2 → (Dd n A : ℚ) + 1 ≤ Rcnt n (rho5 (b i)) :=
    fun i hi hlow => kept_tail (hbA' i hi) (mem_Ak.1 (hbA i hi)).2 (hcls i hi) hlow
  -- the low sockets
  set Lf := (range (m + 1)).filter (fun i => rho5 (b i) < 1 / 2) with hLf
  have hLX : (Lf.card : ℚ) + X.card ≤ cR * n := by
    have hsub : Lf.image b ∪ X ⊆ {x ∈ Icc 1 n | (IsT x ∨ IsU x) ∧ rho5 x ≤ 1 / 2} := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
        have hi' := mem_filter.1 hi
        have him := Nat.lt_succ_iff.1 (mem_range.1 hi'.1)
        rw [mem_filter]
        exact ⟨hA (hbA' i him), hcls i him, hi'.2.le⟩
      · have hz' := mem_filter.1 hz
        rw [mem_filter]
        exact ⟨hA hz'.1, hz'.2.1, hz'.2.2.1.le⟩
    have hdis : Disjoint (Lf.image b) X := by
      rw [disjoint_left]
      intro z hz hzX
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      have him := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hi).1)
      exact (mem_Ak.1 (hbA i him)).2 hzX
    have hinjL : (Lf.image b).card = Lf.card := by
      apply card_image_of_injOn
      intro i hi i' hi' e
      rw [coe_filter] at hi hi'
      exact hinj i (Nat.lt_succ_iff.1 (mem_range.1 hi.1)) i'
        (Nat.lt_succ_iff.1 (mem_range.1 hi'.1)) e
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdis, hinjL] at h1
    have h2 := rcnt_bound n (s := 1 / 2) (by norm_num)
    have : (2 * (1 / 2 : ℚ)) ^ 69 = 1 := by norm_num
    rw [this, mul_one] at h2
    have h1' : ((Lf.card + X.card : ℕ) : ℚ) ≤ Rcnt n (1 / 2) := by exact_mod_cast h1
    push_cast at h1'
    linarith
  -- the tail count
  set Tm := ((range m).filter (TailD b)).card with hTm
  have hTm2 : Tm ≤ 2 * Lf.card := by
    have hsub : (range m).filter (TailD b) ⊆
        ((range m).filter (fun k => rho5 (b k) < 1 / 2)) ∪
          ((range m).filter (fun k => rho5 (b (k + 1)) < 1 / 2)) := by
      intro k hk
      have hk' := mem_filter.1 hk
      rw [mem_union, mem_filter, mem_filter]
      rcases hk'.2 with h | h
      · exact Or.inl ⟨hk'.1, h⟩
      · exact Or.inr ⟨hk'.1, h⟩
    have h1 : ((range m).filter (fun k => rho5 (b k) < 1 / 2)).card ≤ Lf.card := by
      apply card_le_card
      intro k hk
      have hk' := mem_filter.1 hk
      rw [mem_filter, mem_range]
      exact ⟨by have := mem_range.1 hk'.1; omega, hk'.2⟩
    have h2 : ((range m).filter (fun k => rho5 (b (k + 1)) < 1 / 2)).card ≤ Lf.card := by
      apply card_le_card_of_injOn (fun k => k + 1)
      · intro k hk
        rw [coe_filter] at hk
        show k + 1 ∈ Lf
        rw [mem_filter, mem_range]
        exact ⟨by have := mem_range.1 hk.1; omega, hk.2⟩
      · intro k _ k' _ e
        simp only at e
        omega
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [← hTm] at this
    omega
  -- the core dichotomy
  have hg0 := hcore.map_sub (σ := σ) (by
    have hcnt' : (Sins : ℚ) + sb ≤ 2 * X.card + 3 := by exact_mod_cast hcnt
    have : (0 : ℚ) ≤ Sins := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ Lf.card := Nat.cast_nonneg _
    rw [hσ]; linarith)
  rw [Multiset.map_map, Multiset.map_coe, List.map_map] at hg0
  set Δ : ℚ := q * nd + 21 - σ with hΔ
  -- real bounds
  have hbase_lb : ∀ k < m, ¬ TailD b k → q * LamZ d rh t b tE k - σ ≤
      ((demand A b tE blk k).card : ℚ) := by
    intro k hk hnt
    have h := demand_boxZ H t (1 + sb) (by positivity) b tE blk hblk k
      ⟨hbA' k hk.le, hbA' (k + 1) hk⟩ ⟨hcls k hk.le, hcls (k + 1) hk⟩ (hU k hk)
    rw [lamZ_eq_rho hnt]
    exact h
  refine goodList_of_split3 (ℓ := fun k => ((demand A b tE blk k).card : ℚ))
    (P := fun k => ¬ Ins k ∧ ¬ TailD b k) (Θ := TailD b) (Δ := Δ) (I0 := q / 5 - σ)
    (S := Sins) (Tm := Tm) (fun _ _ => le_rfl) ?_ ?_ ?_ ?_ le_rfl ?_ ?_
  · intro v
    have hdich := dichotomy_of_dgood hg0 v
    have hle : ((range m).filter (fun k => (¬ Ins k ∧ ¬ TailD b k) ∧
        ((demand A b tE blk k).card : ℚ) ≤ v)).card ≤
        ((range mc).filter (fun i => (((fun l => max 0 (l - σ)) ∘ fun x => q * x) ∘ c) i <
          (v : ℚ) + 1)).card := by
      apply card_le_card_of_injOn g
      · intro k hk
        rw [coe_filter] at hk
        obtain ⟨hkm, ⟨hni, hnt⟩, hkv⟩ := hk
        have hkm' := mem_range.1 hkm
        obtain ⟨hgk, hgc⟩ := hg k hkm' hni
        rw [coe_filter]
        refine ⟨mem_range.2 hgk, ?_⟩
        have h1 := hbase_lb k hkm' hnt
        rw [hgc] at h1
        simp only [Function.comp]
        have : (0 : ℚ) ≤ v := Nat.cast_nonneg _
        rw [max_lt_iff]; constructor <;> linarith
      · intro k hk k' hk' e
        rw [coe_filter] at hk hk'
        exact hginj k (mem_range.1 hk.1) k' (mem_range.1 hk'.1) hk.2.1.1 hk'.2.1.1 e
    rcases hdich with h0 | hlt
    · left; exact Nat.le_zero.1 (hle.trans (le_of_eq h0))
    · right
      have h3 : (((range m).filter (fun k => (¬ Ins k ∧ ¬ TailD b k) ∧
          ((demand A b tE blk k).card : ℚ) ≤ v)).card : ℚ) ≤
          ((range mc).filter (fun i => (((fun l => max 0 (l - σ)) ∘ fun x => q * x) ∘ c) i <
            (v : ℚ) + 1)).card := by exact_mod_cast hle
      linarith
  · intro k hk hnp hnt
    have hIk : Ins k := by
      by_contra hc; exact hnp ⟨hc, hnt⟩
    have h1 := hbase_lb k hk hnt
    have h2 := hins k hk hIk
    have := mul_le_mul_of_nonneg_left h2 hq.le
    linarith
  · refine le_trans (card_le_card ?_) hSins
    intro k hk
    have hk' := mem_filter.1 hk
    rw [mem_filter]
    refine ⟨hk'.1, ?_⟩
    by_contra hc; exact hk'.2.1 ⟨hc, hk'.2.2⟩
  · intro v
    exact tail_good hB hused (fun k hk _ => by
      have h1 := demand_ge hA hn0 b tE blk k ⟨hbA' k hk.le, hbA' (k + 1) hk⟩
        ⟨hcls k hk.le, hcls (k + 1) hk⟩ (hU k hk)
      have hk1 := mem_Icc.1 (hA (hbA' k hk.le))
      have hk2 := mem_Icc.1 (hA (hbA' (k + 1) hk))
      have h2 := pow_omega_pair_le H.hnP (by omega) (by omega) hk1.2 hk2.2
      have hn6 : (n : ℚ) = 6 * q := by rw [hqdef]; ring
      rw [hn6] at h2
      show _ ≤ ((demand A b tE blk k).card : ℚ)
      rw [← hqdef] at h1
      nlinarith) v
  · have hcnt' : (Sins : ℚ) + sb ≤ 2 * X.card + 3 := by exact_mod_cast hcnt
    have hTm' : (Tm : ℚ) ≤ 2 * Lf.card := by exact_mod_cast hTm2
    have hsb : (0 : ℚ) ≤ sb := Nat.cast_nonneg _
    push_cast
    rw [hΔ, hσ]
    linarith
  · have hcnt' : (Sins : ℚ) + sb ≤ 2 * X.card + 3 := by exact_mod_cast hcnt
    have hTm' : (Tm : ℚ) ≤ 2 * Lf.card := by exact_mod_cast hTm2
    push_cast
    rw [hσ]
    linarith

end Erdos883.AsymBoxG
