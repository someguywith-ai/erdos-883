import Erdos883.MidSoundS1

/-!
# Mid-range soundness (F5), part S2: certificate ⇒ goodness for the strip shapes

* `bBound_two`, `bBound_one` : `bBound` of segment lists in Cell-Lemma terms.
* `cell_bridge_ge2` : shape (B) for every `M ≥ 2` under the sharper `N ≤ L q`
  (for `M = 2` the generic `N ≤ Lq + 1` is not enough: F4's finding (1)).
* `core_BF`, `core_B`, `core_F` : a certified slack of the model segment list makes the real
  framed lists good.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Asym.Box Erdos883.Mid Erdos883.Cell

/-! ## `bBound` of segment lists -/

lemma rv_false {α : Type*} (l : List α) : rv false l = l := rfl

lemma rv_nil {α : Type*} (o : Bool) : rv o ([] : List α) = [] := by
  unfold rv; split_ifs <;> rfl

theorem bBound_two (w1 w2 : ℚ) (φ1 φ2 : ℚ → ℚ → ℚ) (G1 G2 : ℚ → ℚ) (p1 e1 p2 e2 : ℚ)
    {M1 M2 : ℕ} (h1 : 1 ≤ M1) (h2 : 1 ≤ M2) (o : Bool) (D q E v : ℚ) :
    bBound ⟨(segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1) ++
        rv o (segItems 1 w2 (flb φ2 p2 (cellVal G2 w2) M2 e2) (M2 + 1))).map Prod.fst,
      (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1) ++
        rv o (segItems 1 w2 (flb φ2 p2 (cellVal G2 w2) M2 e2) (M2 + 1))).map Prod.snd, D⟩ q E v =
      q * (w1 * selCount φ1 G1 w1 M1 v + w2 * selCount φ2 G2 w2 M2 v) +
      ((((if φ1 p1 (cellVal G1 w1 (ilIdx M1 0)) ≤ v then 1 else 0) +
          (if φ1 (cellVal G1 w1 (ilIdx M1 (M1 - 1))) e1 ≤ v then 1 else 0)) +
        ((if φ2 p2 (cellVal G2 w2 (ilIdx M2 0)) ≤ v then 1 else 0) +
          (if φ2 (cellVal G2 w2 (ilIdx M2 (M2 - 1))) e2 ≤ v then 1 else 0)) : ℕ) : ℚ) +
      ((runCount φ1 G1 w1 M1 v + runCount φ2 G2 w2 M2 v : ℕ) : ℚ) + q * D + E := by
  have hm1 := seg_mass 0 w1 false φ1 G1 p1 e1 h1 v
  have hu1 := seg_units 0 w1 false φ1 G1 p1 e1 h1 v
  have hr1 := seg_runs 0 w1 false φ1 G1 p1 e1 h1 v
  have hm2 := seg_mass 1 w2 o φ2 G2 p2 e2 h2 v
  have hu2 := seg_units 1 w2 o φ2 G2 p2 e2 h2 v
  have hr2 := seg_runs 1 w2 o φ2 G2 p2 e2 h2 v
  rw [rv_false] at hm1 hu1 hr1
  unfold bBound
  rw [massBelow_ps, runsAt_ps]
  simp only [List.map_append, List.sum_append]
  rw [hm1, hu1, hm2, hu2]
  have hc0 : ∀ c, chainSorted (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1) ++
      rv o (segItems 1 w2 (flb φ2 p2 (cellVal G2 w2) M2 e2) (M2 + 1))) (0, c) =
      chainSorted (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1)) (0, c) := by
    intro c
    apply chainSorted_append_right
    rw [chainPairs_rv, chainPairs_seg_other 1 0 (by omega), rv_nil]
  have hc1 : ∀ c, chainSorted (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1) ++
      rv o (segItems 1 w2 (flb φ2 p2 (cellVal G2 w2) M2 e2) (M2 + 1))) (1, c) =
      chainSorted (rv o (segItems 1 w2 (flb φ2 p2 (cellVal G2 w2) M2 e2) (M2 + 1))) (1, c) := by
    intro c
    apply chainSorted_append_left
    rw [chainPairs_seg_other 0 1 (by omega)]
  rw [hc0, hc0, hc1, hc1]
  have e3 : ((runsChain v (chainSorted (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1)) (0, 0)) none +
      runsChain v (chainSorted (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1)) (0, 1)) none +
      runsChain v (chainSorted (rv o (segItems 1 w2 (flb φ2 p2 (cellVal G2 w2) M2 e2) (M2 + 1))) (1, 0)) none +
      runsChain v (chainSorted (rv o (segItems 1 w2 (flb φ2 p2 (cellVal G2 w2) M2 e2) (M2 + 1))) (1, 1)) none
      : ℕ) = runCount φ1 G1 w1 M1 v + runCount φ2 G2 w2 M2 v) := by
    rw [← hr1, ← hr2]; ring
  rw [e3]

theorem bBound_one (w1 : ℚ) (φ1 : ℚ → ℚ → ℚ) (G1 : ℚ → ℚ) (p1 e1 : ℚ)
    {M1 : ℕ} (h1 : 1 ≤ M1) (D q E v : ℚ) :
    bBound ⟨(segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1)).map Prod.fst,
      (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1)).map Prod.snd, D⟩ q E v =
      q * (w1 * selCount φ1 G1 w1 M1 v) +
      (((if φ1 p1 (cellVal G1 w1 (ilIdx M1 0)) ≤ v then 1 else 0) +
          (if φ1 (cellVal G1 w1 (ilIdx M1 (M1 - 1))) e1 ≤ v then 1 else 0) : ℕ) : ℚ) +
      ((runCount φ1 G1 w1 M1 v : ℕ) : ℚ) + q * D + E := by
  have hm1 := seg_mass 0 w1 false φ1 G1 p1 e1 h1 v
  have hu1 := seg_units 0 w1 false φ1 G1 p1 e1 h1 v
  have hr1 := seg_runs 0 w1 false φ1 G1 p1 e1 h1 v
  rw [rv_false] at hm1 hu1 hr1
  unfold bBound
  rw [massBelow_ps, runsAt_ps, hm1, hu1]
  have h10 : ∀ c, chainSorted (segItems 0 w1 (flb φ1 p1 (cellVal G1 w1) M1 e1) (M1 + 1)) (1, c) = [] := by
    intro c
    unfold chainSorted
    rw [chainPairs_seg_other 0 1 (by omega)]
    rfl
  rw [h10, h10]
  simp only [runsChain, add_zero]
  rw [hr1]

lemma mem_rv {α : Type*} {o : Bool} {a : α} {l : List α} : a ∈ rv o l ↔ a ∈ l := by
  unfold rv; split_ifs <;> simp

/-- Membership of the model lower bounds in a segment. -/
lemma mem_seg_fst {f : ℕ} {w : ℚ} {o : Bool} {φ : ℚ → ℚ → ℚ} {p e : ℚ} {x : ℕ → ℚ} {M : ℕ}
    (hM : 1 ≤ M) {μ : ℚ} (hμ : μ ∈ framedLBs φ p x M e) :
    ∃ it ∈ (rv o (segItems f w (flb φ p x M e) (M + 1))).map Prod.fst, it.1 = μ := by
  rw [framedLBs_eq_flb φ p x hM e] at hμ
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hμ
  have hmem : (if 1 ≤ i ∧ i + 2 ≤ M + 1 then ((flb φ p x M e i, w, 0), some (f, (i - 1) % 2, (i - 1) / 2))
      else ((flb φ p x M e i, 0, 1), none) : Item × Option (ℕ × ℕ × ℕ)) ∈
      rv o (segItems f w (flb φ p x M e) (M + 1)) := by
    have : _ ∈ segItems f w (flb φ p x M e) (M + 1) := List.mem_map.2 ⟨i, hi, rfl⟩
    exact mem_rv.2 this
  refine ⟨_, List.mem_map.2 ⟨_, hmem, rfl⟩, ?_⟩
  split_ifs <;> rfl

/-! ## Shape (B) for `M ≥ 2` under `N ≤ L q` -/

theorem cell_bridge_ge2 (G : ℚ → ℚ) (φ : ℚ → ℚ → ℚ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b') (hsym : ∀ a b, φ a b = φ b a)
    {q L w : ℚ} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 2 ≤ M)
    (hML : (M : ℚ) * w ≤ L) (hN1 : 2 ≤ N) (hN : (N : ℚ) ≤ L * q)
    (x : ℕ → ℚ) (hx : ∀ r : ℕ, r < N → G (L - ((N : ℚ) - 1 - r) / q) ≤ x r)
    {u rs : ℚ} (hu : rs ≤ u) (v : ℚ) :
    (cntLe ((framedLBs φ u x (N - 1) (x (N - 1)) : List ℚ) : Multiset ℚ) v : ℚ) ≤
      q * w * selCount φ G w (M - 1) v + runCount φ G w (M - 1) v + q * (L - M * w) + 2 * q * w +
      ((if φ rs (cellVal G w (ilIdx (M - 1) 0)) ≤ v then 1 else 0 : ℕ) +
        (if φ (cellVal G w (ilIdx (M - 1) (M - 1 - 1))) (cellVal G w (M - 1)) ≤ v
          then 1 else 0 : ℕ) : ℕ) ∧
    (∀ lam ∈ framedLBs φ u x (N - 1) (x (N - 1)),
      ∃ mu ∈ framedLBs φ rs (cellVal G w) (M - 1) (cellVal G w (M - 1)), mu ≤ lam) := by
  rcases Nat.lt_or_ge M 3 with h2 | h3
  · have hM2 : M = 2 := by omega
    subst hM2
    have hw0 : 0 < w := by
      by_contra h; push Not at h; nlinarith
    have hge : ∀ r, r < N → ∀ s, s ≤ L - ((N : ℚ) - 1 - r) / q → G s ≤ x r :=
      fun r hr s hs => le_trans (hG hs) (hx r hr)
    have cN : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    -- every entry is `≥ G 0`
    have hlow : ∀ r, r < N → G 0 ≤ x r := by
      intro r hr
      refine hge r hr 0 ?_
      have : (r : ℚ) ≥ 0 := Nat.cast_nonneg _
      rw [sub_nonneg, div_le_iff₀ hq]; nlinarith
    -- an entry with `2 (N - 1 - r) ≤ N` is `≥ G w`
    have hhigh : ∀ r, r < N → 2 * (N - 1 - r) ≤ N → G w ≤ x r := by
      intro r hr hle
      refine hge r hr w ?_
      have e : (((N - 1 - r : ℕ)) : ℚ) = (N : ℚ) - 1 - r := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have h2 : ((2 * (N - 1 - r) : ℕ) : ℚ) ≤ N := by exact_mod_cast hle
      push_cast at h2
      rw [e] at h2
      have h3 : ((N : ℚ) - 1 - r) / q ≤ L / 2 := by
        rw [div_le_iff₀ hq]; nlinarith
      push_cast at hML
      linarith
    have hc0 : cellVal G w 0 = G 0 := by simp [cellVal]
    have hc1 : cellVal G w 1 = G w := by simp [cellVal]
    have hmodel : framedLBs φ rs (cellVal G w) (2 - 1) (cellVal G w (2 - 1)) =
        [φ rs (G 0), φ (G 0) (G w)] := by
      simp [framedLBs, ilIdx, hc0, hc1]
    refine ⟨?_, ?_⟩
    · have hsel : selCount φ G w (2 - 1) v = 0 := by simp [selCount]
      have hrun : runCount φ G w (2 - 1) v = 0 := by simp [runCount]
      have hlen : (framedLBs φ u x (N - 1) (x (N - 1))).length = N := by
        simp [framedLBs]; omega
      have hc : cntLe ((framedLBs φ u x (N - 1) (x (N - 1)) : List ℚ) : Multiset ℚ) v ≤ N := by
        unfold cntLe
        calc _ ≤ Multiset.card ((framedLBs φ u x (N - 1) (x (N - 1)) : List ℚ) : Multiset ℚ) :=
              Multiset.card_le_card (Multiset.filter_le _ _)
          _ = N := by rw [Multiset.coe_card, hlen]
      have hc' : (cntLe ((framedLBs φ u x (N - 1) (x (N - 1)) : List ℚ) : Multiset ℚ) v : ℚ) ≤ N := by
        exact_mod_cast hc
      rw [hsel, hrun]
      push_cast
      have : (0 : ℚ) ≤ (if φ rs (cellVal G w (ilIdx (2 - 1) 0)) ≤ v then 1 else 0 : ℕ) +
          (if φ (cellVal G w (ilIdx (2 - 1) (2 - 1 - 1))) (cellVal G w (2 - 1)) ≤ v then 1 else 0 : ℕ) := by
        positivity
      push_cast at this
      nlinarith
    · intro lam hlam
      rw [hmodel]
      unfold framedLBs at hlam
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
        List.not_mem_nil, or_false] at hlam
      rcases hlam with rfl | ⟨k, hk, rfl⟩ | rfl
      · refine ⟨φ rs (G 0), by simp, hφ _ _ _ _ hu (hlow _ ?_)⟩
        have := ilIdx_lt (L := N - 1) (k := 0) (by omega); omega
      · refine ⟨φ (G 0) (G w), by simp, ?_⟩
        unfold pairLB
        rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
        · rw [ilIdx_two_mul, ilIdx_two_mul_add_one, hsym (G 0)]
          exact hφ _ _ _ _ (hhigh _ (by omega) (by omega)) (hlow _ (by omega))
        · rw [ilIdx_two_mul_add_one, ilIdx_two_mul_add_two]
          exact hφ _ _ _ _ (hlow _ (by omega)) (hhigh _ (by omega) (by omega))
      · refine ⟨φ (G 0) (G w), by simp, hφ _ _ _ _ (hlow _ ?_) (hhigh _ (by omega) (by omega))⟩
        have := ilIdx_lt (L := N - 1) (k := N - 1 - 1) (by omega); omega
  · have hN' : (N : ℚ) ≤ L * q + 1 := by linarith
    obtain ⟨h1, h2⟩ := cell_bridge2 G φ hG hφ hsym hq hw h3 hML hN1 hN' x hx hu v
    exact ⟨h1.le, h2⟩


/-! ## Certificate ⇒ goodness -/

/-- The two-segment model list of TU / UU (`t ≥ 1`). -/
def psBF (φB φT : ℚ → ℚ → ℚ) (GB GT : ℚ → ℚ) (wB wT : ℚ) (Mb Mt : ℕ) (rs a' e' : ℚ) (o : Bool) :
    List (Item × Option (ℕ × ℕ × ℕ)) :=
  segItems 0 wB (flb φB rs (cellVal GB wB) (Mb - 1) (cellVal GB wB (Mb - 1))) (Mb - 1 + 1) ++
    rv o (segItems 1 wT (flb φT (if o then e' else a') (cellVal GT wT) Mt (if o then a' else e'))
      (Mt + 1))

/-- The real `T`-part list (orientation `o`). -/
def realT (φT : ℚ → ℚ → ℚ) (a : ℚ) (x : ℕ → ℚ) (N : ℕ) (e : ℚ) (o : Bool) : List ℚ :=
  if o then framedLBs φT e x N a else framedLBs φT a x N e

section core

variable {φB φT : ℚ → ℚ → ℚ}
  (hφB : ∀ a a' b b', a ≤ a' → b ≤ b' → φB a b ≤ φB a' b') (hsB : ∀ a b, φB a b = φB b a)
  (hφT : ∀ a a' b b', a ≤ a' → b ≤ b' → φT a b ≤ φT a' b') (hsT : ∀ a b, φT a b = φT b a)
  {GB GT : ℚ → ℚ} (hGB : Monotone GB) (hGT : Monotone GT)
  {q wB wT LB LT : ℚ} {Mb Mt NB NT : ℕ} (hq : 0 < q) (hwB : 1 ≤ wB * q) (hwT : 1 ≤ wT * q)
  (hMb : 2 ≤ Mb) (hMt : 2 ≤ Mt) (hLB : (Mb : ℚ) * wB = LB) (hLT : (Mt : ℚ) * wT = LT)

include hφB hsB hφT hsT hGB hGT hq hwB hwT hMb hMt hLB hLT in
/-- **Shape B + F** (TU / UU with a `T`-block of `N_T ≥ 1` window elements). -/
theorem core_BF (hNB2 : 2 ≤ NB) (hNB : (NB : ℚ) ≤ LB * q) (hNT1 : 1 ≤ NT)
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
    obtain ⟨hB, -⟩ := cell_bridge_ge2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB2 hNB xB hxB
      hu v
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
    · obtain ⟨mu, hmu, hle⟩ := (cell_bridge_ge2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB2 hNB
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

omit hφT hsT hGT hLT in
include hφB hsB hGB hq hwB hwT hMb hMt hLB in
/-- **Shape B alone** (TU with `t = 1`: the pad is inserted afterwards). -/
theorem core_B (hNB2 : 2 ≤ NB) (hNB : (NB : ℚ) ≤ LB * q)
    (xB : ℕ → ℚ) (hxB : ∀ r : ℕ, r < NB → GB (LB - ((NB : ℚ) - 1 - r) / q) ≤ xB r)
    {u rs a' e' : ℚ} (hu : rs ≤ u) (o : Bool)
    {D uw err need : ℚ} (hD : 2 * wB + wT ≤ D) (hqu : 1 ≤ q * uw) (herr : 0 ≤ err)
    (hslack : need ≤ slackPv K0 ⟨(psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst,
      (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.snd, D⟩ uw err) :
    DGood (q * need + err + 22)
      ((((framedLBs φB u xB (NB - 1) (xB (NB - 1)) : List ℚ) : Multiset ℚ)).map (q * ·)) := by
  have hMb1 : 1 ≤ Mb - 1 := by omega
  have key := built_dgood ⟨(psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst,
      (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.snd, D⟩ (E := 0) hq hqu herr hslack
    (((framedLBs φB u xB (NB - 1) (xB (NB - 1)) : List ℚ) : Multiset ℚ)) ?_ ?_
  · rwa [show q * need + err + 22 - 0 = q * need + err + 22 by ring] at key
  · intro v
    show ((cntLe _ v : ℕ) : ℚ) ≤ _
    unfold psBF
    rw [bBound_two wB wT φB φT GB GT rs _ _ _ hMb1 (by omega) o D q 0 v]
    obtain ⟨hB, -⟩ := cell_bridge_ge2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB2 hNB xB hxB
      hu v
    rw [hLB] at hB
    have hwT0 : 0 ≤ wT := by
      by_contra h; push Not at h; nlinarith
    have hDq := mul_le_mul_of_nonneg_left hD hq.le
    have h1 : (0 : ℚ) ≤ q * (wT * selCount φT GT wT Mt v) := by positivity
    push_cast at hB ⊢
    have h2 : (0 : ℚ) ≤ ((if φT (if o then e' else a') (cellVal GT wT (ilIdx Mt 0)) ≤ v then 1 else 0 : ℕ) : ℚ) +
        ((if φT (cellVal GT wT (ilIdx Mt (Mt - 1))) (if o then a' else e') ≤ v then 1 else 0 : ℕ) : ℚ) := by
      positivity
    have h3 : (0 : ℚ) ≤ (runCount φT GT wT Mt v : ℚ) := by positivity
    push_cast at h2
    nlinarith
  · intro lam hlam
    obtain ⟨mu, hmu, hle⟩ := (cell_bridge_ge2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB2 hNB
      xB hxB hu 0).2 lam (Multiset.mem_coe.1 hlam)
    obtain ⟨it, hit, hit1⟩ := mem_seg_fst (f := 0) (w := wB) (o := false) hMb1 hmu
    refine ⟨it, ?_, hit1 ▸ hle⟩
    show it ∈ (psBF φB φT GB GT wB wT Mb Mt rs a' e' o).map Prod.fst
    unfold psBF
    rw [List.map_append]
    exact List.mem_append_left _ hit

end core

/-- **Shape F** (UU0: the bridge path `[u'] ++ IL(window) ++ [u*]`). -/
theorem core_F {φB : ℚ → ℚ → ℚ}
    (hφB : ∀ a a' b b', a ≤ a' → b ≤ b' → φB a b ≤ φB a' b') (hsB : ∀ a b, φB a b = φB b a)
    {GB : ℚ → ℚ} (hGB : Monotone GB) {q wB LB : ℚ} {Mb NB : ℕ} (hq : 0 < q) (hwB : 1 ≤ wB * q)
    (hMb : 2 ≤ Mb) (hLB : (Mb : ℚ) * wB = LB) (hNB1 : 1 ≤ NB) (hNB : (NB : ℚ) ≤ LB * q + 1)
    (xB : ℕ → ℚ) (hxB : ∀ r : ℕ, r < NB → GB (LB - ((NB : ℚ) - 1 - r) / q) ≤ xB r)
    {a a' e e' : ℚ} (ha : a' ≤ a) (he : e' ≤ e)
    {D uw err need : ℚ} (hD : wB ≤ D) (hqu : 1 ≤ q * uw) (herr : 0 ≤ err)
    (hslack : need ≤ slackPv K0
      ⟨(segItems 0 wB (flb φB a' (cellVal GB wB) Mb e') (Mb + 1)).map Prod.fst,
       (segItems 0 wB (flb φB a' (cellVal GB wB) Mb e') (Mb + 1)).map Prod.snd, D⟩ uw err) :
    DGood (q * need + err + 21)
      ((((framedLBs φB a xB NB e : List ℚ) : Multiset ℚ)).map (q * ·)) := by
  have key := built_dgood ⟨(segItems 0 wB (flb φB a' (cellVal GB wB) Mb e') (Mb + 1)).map Prod.fst,
       (segItems 0 wB (flb φB a' (cellVal GB wB) Mb e') (Mb + 1)).map Prod.snd, D⟩ (E := 1) hq hqu
    herr hslack (((framedLBs φB a xB NB e : List ℚ) : Multiset ℚ)) ?_ ?_
  · rwa [show q * need + err + 22 - 1 = q * need + err + 21 by ring] at key
  · intro v
    show ((cntLe _ v : ℕ) : ℚ) ≤ _
    rw [bBound_one wB φB GB a' e' (by omega) D q 1 v]
    obtain ⟨hF, -⟩ := cell_framed2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB1 hNB xB hxB ha
      he v
    rw [hLB] at hF
    have hDq := mul_le_mul_of_nonneg_left hD hq.le
    push_cast at hF ⊢
    nlinarith
  · intro lam hlam
    obtain ⟨mu, hmu, hle⟩ := (cell_framed2 GB φB hGB hφB hsB hq hwB hMb (le_of_eq hLB) hNB1 hNB xB
      hxB ha he 0).2 lam (Multiset.mem_coe.1 hlam)
    obtain ⟨it, hit, hit1⟩ := mem_seg_fst (f := 0) (w := wB) (o := false) (by omega) hmu
    exact ⟨it, hit, hit1 ▸ hle⟩

end Erdos883.MidSound
