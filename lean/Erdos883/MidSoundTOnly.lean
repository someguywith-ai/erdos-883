import Erdos883.MidChains
import Erdos883.CellShapes
import Erdos883.CellRuns
import Erdos883.ShiftLemma
import Erdos883.AssemblyCn

/-!
# Mid-range soundness (F4), part 1: the bulk `T`-only Hall list (`buildTOnly`)

Glue between F1's evaluator `buildTOnly` / `slackPv` and F2's bulk Cell Lemma:

* `buildTOnly_eq` : the built list in canonical form (pair LBs of the interleaved cells).
* `massBelow_tonly`, `runsAt_tonly` : `Mass(v) = w · selCount(v)`, `RUNS(v) = runCount(v)`.
* `cell_bulk2` : the bulk Cell Lemma for every `M ≥ 2` (F2's `cell_bulk` needs `M ≥ 3`; the case
  `M = 2` is elementary for a symmetric `φ`).
* `tonly_dgood` : a certified slack `≥ need` makes the real bulk list (scaled by `q`)
  `(q·need + e + 21)`-good.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Asym.Box Erdos883.Mid Erdos883.Cell

/-- The lower-bound function of a connector, made monotone on all of `ℚ`. -/
def phiT (dE : ℚ) (a b : ℚ) : ℚ := 2 * (max a 0 * max b 0) - dE

lemma phiT_mono (dE : ℚ) : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → phiT dE a b ≤ phiT dE a' b' := by
  intro a a' b b' ha hb
  unfold phiT
  have h1 : max a 0 ≤ max a' 0 := max_le_max ha le_rfl
  have h2 : max b 0 ≤ max b' 0 := max_le_max hb le_rfl
  have := mul_le_mul h1 h2 (le_max_right _ _) (le_trans (le_max_right _ _) h1)
  linarith

lemma phiT_symm (dE a b : ℚ) : phiT dE a b = phiT dE b a := by unfold phiT; ring

lemma phiT_of_nonneg {dE a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : phiT dE a b = 2 * (a * b) - dE := by
  simp [phiT, max_eq_left ha, max_eq_left hb]

theorem flatMap_single_eq {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The cells of a nonempty window. -/
theorem cells_eq (c : Mid.Ctx) (Q : ℚ → ℚ) {lo hi : ℚ} (hlh : lo < hi) :
    c.cells Q lo hi =
      ((List.range c.M).map (fun i : ℕ => Q (lo + (hi - lo) / c.M * (i : ℚ))), (hi - lo) / c.M) := by
  unfold Mid.Ctx.cells
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' (not_le.2 hlh))]
  simp only [Prod.mk.injEq, and_true]
  simp only [List.map_eq_map, bind_pure_comp]
  rw [List.map_map]; rfl

/-- Canonical tagged items of `buildTOnly`. -/
def tItems (G : ℚ → ℚ) (w dE : ℚ) (M : ℕ) : List (Item × Option (ℕ × ℕ × ℕ)) :=
  (List.range (M - 1)).map fun i =>
    ((pairLB (phiT dE) (cellVal G w) M i, w, 0), some (1, i % 2, i / 2))

theorem iseq_getD_cells (Q : ℚ → ℚ) (lo w : ℚ) (M i : ℕ) (hi : i < M) :
    (iseq ((List.range M).map (fun i : ℕ => Q (lo + w * (i : ℚ))))).getD i 0 =
      cellVal (fun s => Q (lo + s)) w (ilIdx M i) := by
  unfold iseq cellVal
  rw [List.getD_eq_getElem?_getD]
  simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range hi,
    Option.map_some]
  rw [List.getD_eq_getElem?_getD]
  simp [ilIdx_lt hi, mul_comm]

theorem buildTOnly_eq (c : Mid.Ctx) (lo hi dE : ℚ) (hlh : lo < hi) (hQ0 : ∀ s, 0 ≤ c.mdl.QT s) :
    buildTOnly c (lo, hi) dE =
      ⟨(tItems (fun s => c.mdl.QT (lo + s)) ((hi - lo) / c.M) dE c.M).map Prod.fst,
       (tItems (fun s => c.mdl.QT (lo + s)) ((hi - lo) / c.M) dE c.M).map Prod.snd,
       (hi - lo) / c.M⟩ := by
  unfold buildTOnly
  rw [cells_eq c c.mdl.QT hlh]
  have hlen : (iseq ((List.range c.M).map
      (fun i : ℕ => c.mdl.QT (lo + (hi - lo) / c.M * (i : ℚ))))).length = c.M := by simp [iseq]
  have hits : ((List.range ((iseq ((List.range c.M).map
      (fun i : ℕ => c.mdl.QT (lo + (hi - lo) / c.M * (i : ℚ))))).length - 1)).map fun i =>
      ((2 * ((iseq ((List.range c.M).map
          (fun i : ℕ => c.mdl.QT (lo + (hi - lo) / c.M * (i : ℚ))))).getD i 0 *
        (iseq ((List.range c.M).map
          (fun i : ℕ => c.mdl.QT (lo + (hi - lo) / c.M * (i : ℚ))))).getD (i + 1) 0)
        - dE, (hi - lo) / c.M, (0 : ℕ)), some (1, i % 2, i / 2))) =
      tItems (fun s => c.mdl.QT (lo + s)) ((hi - lo) / c.M) dE c.M := by
    rw [hlen]
    unfold tItems
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [iseq_getD_cells _ _ _ _ _ (by omega), iseq_getD_cells _ _ _ _ _ (by omega)]
    unfold pairLB
    rw [phiT_of_nonneg (by unfold cellVal; exact hQ0 _) (by unfold cellVal; exact hQ0 _)]
  simp only [Built.mk.injEq]
  rw [hits]
  exact ⟨rfl, rfl, trivial⟩

/-! ## Mass, runs and the slack of the canonical list -/

lemma foldl_mass (w v : ℚ) : ∀ (l : List ℚ) (acc : ℚ × ℕ),
    (l.map (fun k => ((k, w, 0) : Item))).foldl
      (fun acc it => if it.1 ≤ v then (acc.1 + it.2.1, acc.2 + it.2.2) else acc) acc =
      (acc.1 + w * ((l.filter (fun k => decide (k ≤ v))).length : ℚ), acc.2)
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.map_cons, List.foldl_cons]
    by_cases h : a ≤ v
    · rw [if_pos h, foldl_mass w v l, List.filter_cons_of_pos (by simpa using h)]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_zero, Prod.mk.injEq, and_true]
      ring
    · rw [if_neg h, foldl_mass w v l, List.filter_cons_of_neg (by simpa using h)]

lemma length_filter_eq_cntLe (l : List ℚ) (v : ℚ) :
    (l.filter (fun k => decide (k ≤ v))).length = cntLe (l : Multiset ℚ) v := by
  unfold cntLe
  rw [Multiset.filter_coe, Multiset.coe_card]

lemma tItems_fst (G : ℚ → ℚ) (w dE : ℚ) (M : ℕ) :
    (tItems G w dE M).map Prod.fst =
      ((List.range (M - 1)).map (pairLB (phiT dE) (cellVal G w) M)).map
        (fun k => ((k, w, 0) : Item)) := by
  unfold tItems; simp [List.map_map, Function.comp_def]

/-- `Mass(v) = w · selCount(v)` and no unit-weight items. -/
theorem massBelow_tonly (G : ℚ → ℚ) (w dE D : ℚ) (M : ℕ) (v : ℚ) :
    massBelow ⟨(tItems G w dE M).map Prod.fst, (tItems G w dE M).map Prod.snd, D⟩ v =
      (w * (selCount (phiT dE) G w M v : ℚ), 0) := by
  unfold massBelow
  simp only
  rw [tItems_fst, foldl_mass, length_filter_eq_cntLe, cntLe_range_map]
  simp [selCount]

lemma zip_fst_snd {α β : Type*} : ∀ l : List (α × β), (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl
  | a :: l => by simp [zip_fst_snd l]

lemma chainPairs_other (f c n : ℕ) (hf : f ≠ 1) (it : ℕ → Item) :
    chainPairs ((List.range n).map fun i => (it i, some (1, i % 2, i / 2))) (f, c) = [] := by
  unfold chainPairs
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  rw [List.mem_filterMap] at hp
  obtain ⟨a, ha, he⟩ := hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  simp only [Option.some.injEq] at he
  subst he
  simp [Prod.ext_iff, Ne.symm hf]

/-- `RUNS(v)` of the canonical list is the window's `runCount`. -/
theorem runsAt_tonly (G : ℚ → ℚ) (w dE D : ℚ) (M : ℕ) (hM : 1 ≤ M) (v : ℚ) :
    runsAt ⟨(tItems G w dE M).map Prod.fst, (tItems G w dE M).map Prod.snd, D⟩ v =
      runCount (phiT dE) G w M v := by
  rw [runsAt_eq, runCount_eq_chains _ _ _ hM]
  simp only [chains, List.foldl_cons, List.foldl_nil, chainL_eq, zip_fst_snd]
  unfold tItems
  rw [chainPairs_other 0 0 _ (by decide), chainPairs_other 0 1 _ (by decide)]
  rw [chain_bulk 1 0 (M - 1) (by decide), chain_bulk 1 1 (M - 1) (by decide)]
  simp only [List.insertionSort_nil, List.map_nil, runsChain, zero_add]
  rw [runsChain_chain, runsChain_chain]
  have e0 : (M - 1 + 1 - 0) / 2 = M / 2 := by omega
  have e1 : (M - 1 + 1 - 1) / 2 = (M - 1) / 2 := by omega
  rw [e0, e1]
  simp only [mul_zero, add_zero]

lemma foldl_min_le_init : ∀ (l : List ℚ) (a : ℚ), l.foldl min a ≤ a
  | [], a => le_rfl
  | b :: l, a => by
    rw [List.foldl_cons]; exact (foldl_min_le_init l _).trans (min_le_left _ _)

lemma foldl_min_le : ∀ (l : List ℚ) (a x : ℚ), x ∈ l → l.foldl min a ≤ x
  | [], _, _, h => absurd h (List.not_mem_nil)
  | b :: l, a, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (foldl_min_le_init l _).trans (min_le_right _ _)
    · exact foldl_min_le l _ x h

/-- The slack is a lower bound of every item's per-threshold value. -/
theorem slackPv_le (K : Consts) (b : Built) (uw e : ℚ) {it : Item} (hit : it ∈ b.items) :
    slackPv K b uw e ≤ it.1 - (massBelow b it.1).1 - ((massBelow b it.1).2 : ℚ) * uw
      - ((runsAt b it.1 : ℚ) + K.C0) * uw - b.D - (e + K.RES) * uw - K.tail := by
  unfold slackPv
  simp only
  have := foldl_min_le (b.items.map fun it => it.1 - (massBelow b it.1).1 -
    ((massBelow b it.1).2 : ℚ) * uw - ((runsAt b it.1 : ℚ) + K.C0) * uw)
    ((b.items.map fun it => it.1 - (massBelow b it.1).1 -
    ((massBelow b it.1).2 : ℚ) * uw - ((runsAt b it.1 : ℚ) + K.C0) * uw).headD 0) _
    (List.mem_map.2 ⟨it, hit, rfl⟩)
  linarith

/-! ## The bulk Cell Lemma for every `M ≥ 2` -/

/-- `M = 2`: every real pair dominates the single model pair (symmetric `φ`). -/
theorem cell_bulk_two (G : ℚ → ℚ) (φ : ℚ → ℚ → ℚ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b') (hsym : ∀ a b, φ a b = φ b a)
    {q L w : ℚ} {N : ℕ} (hq : 0 < q) (hw0 : 0 ≤ w) (hML : 2 * w ≤ L)
    (hN : (N : ℚ) ≤ L * q + 1)
    (x : ℕ → ℚ) (hx : ∀ r : ℕ, r < N → G (L - ((N : ℚ) - 1 - r) / q) ≤ x r) :
    ∀ k, k < N - 1 → pairLB φ (cellVal G w) 2 0 ≤ pairLB φ x N k := by
  intro k hk
  have hlow : ∀ r, r < N → G 0 ≤ x r := by
    intro r hr
    refine le_trans (hG ?_) (hx r hr)
    have hr' : (r : ℚ) + 1 ≤ N := by exact_mod_cast hr
    rw [sub_nonneg, div_le_iff₀ hq]; nlinarith
  have hhigh : ∀ r, r < N → (((N - 1 - r : ℕ) : ℚ) * 2 ≤ L * q) → G w ≤ x r := by
    intro r hr hle
    refine le_trans (hG ?_) (hx r hr)
    have e : ((N - 1 - r : ℕ) : ℚ) = (N : ℚ) - 1 - r := by
      have : N - 1 - r + r + 1 = N := by omega
      have h2 : (((N - 1 - r) + r + 1 : ℕ) : ℚ) = N := by exact_mod_cast this
      push_cast at h2; linarith
    rw [e] at hle
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hq]; nlinarith
  have hc : pairLB φ (cellVal G w) 2 0 = φ (G w) (G 0) := by
    unfold pairLB cellVal ilIdx; simp
  rw [hc]
  unfold pairLB
  have hk1 : k + 1 < N := by omega
  rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
  · rw [ilIdx_two_mul, ilIdx_two_mul_add_one]
    refine hφ _ _ _ _ (hhigh _ (by omega) ?_) (hlow _ (by omega))
    have e : N - 1 - (N - 1 - b) = b := by omega
    rw [e]
    have : ((2 * b + 1 + 1 : ℕ) : ℚ) ≤ N := by exact_mod_cast hk1
    push_cast at this; linarith
  · rw [ilIdx_two_mul_add_one, ilIdx_two_mul_add_two, hsym (x b)]
    refine hφ _ _ _ _ (hhigh _ (by omega) ?_) (hlow _ (by omega))
    have e : N - 1 - (N - 1 - (b + 1)) = b + 1 := by omega
    rw [e]
    have : ((2 * b + 1 + 1 : ℕ) : ℚ) + 1 ≤ N := by exact_mod_cast hk1
    push_cast at this ⊢; linarith

/-- **Bulk Cell Lemma for `M ≥ 2`** (symmetric `φ`): F2's `cell_bulk` for `M ≥ 3`, and the
elementary case `M = 2`. -/
theorem cell_bulk2 (G : ℚ → ℚ) (φ : ℚ → ℚ → ℚ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b') (hsym : ∀ a b, φ a b = φ b a)
    {q L w : ℚ} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 2 ≤ M)
    (hML : (M : ℚ) * w ≤ L) (hN : (N : ℚ) ≤ L * q + 1)
    (x : ℕ → ℚ) (hx : ∀ r : ℕ, r < N → G (L - ((N : ℚ) - 1 - r) / q) ≤ x r) (v : ℚ) :
    (cntLe (((List.range (N - 1)).map (pairLB φ x N) : List ℚ) : Multiset ℚ) v : ℚ) <
      q * w * selCount φ G w M v + runCount φ G w M v + q * (L - M * w) + q * w + 1 ∧
    (∀ lam ∈ (List.range (N - 1)).map (pairLB φ x N),
      ∃ mu ∈ (List.range (M - 1)).map (pairLB φ (cellVal G w) M), mu ≤ lam) := by
  rcases Nat.lt_or_ge M 3 with h2 | h3
  · have hM2 : M = 2 := by omega
    subst hM2
    have hw0 : 0 ≤ w := by
      by_contra h; push Not at h; nlinarith
    have hdom := cell_bulk_two G φ hG hφ hsym hq hw0 (by exact_mod_cast hML) hN x hx
    refine ⟨?_, fun lam hlam => ?_⟩
    · rw [cntLe_range_map]
      have hsel : selCount φ G w 2 v = if pairLB φ (cellVal G w) 2 0 ≤ v then 1 else 0 := by
        unfold selCount
        simp only [show (2:ℕ) - 1 = 1 from rfl, Finset.range_one, Finset.filter_singleton]
        split_ifs <;> simp
      have hrun : runCount φ G w 2 v = if pairLB φ (cellVal G w) 2 0 ≤ v then 1 else 0 := by
        unfold runCount
        simp only [show (2:ℕ) - 1 = 1 from rfl, Finset.range_one, Finset.filter_singleton]
        split_ifs with h1 h2 h2 <;> simp_all
      rw [hsel, hrun]
      have hqw : 0 ≤ q * w := mul_nonneg hq.le hw0
      have hLw : 0 ≤ q * (L - 2 * w) := mul_nonneg hq.le (by push_cast at hML; linarith)
      split_ifs with h
      · have hle : ((range (N - 1)).filter fun k => pairLB φ x N k ≤ v).card ≤ N - 1 :=
          (card_filter_le _ _).trans (by simp)
        have hL0 : 0 ≤ L := by push_cast at hML; linarith
        have hNL : ((N - 1 : ℕ) : ℚ) ≤ L * q := by
          rcases Nat.eq_zero_or_pos N with h0 | hpos
          · subst h0; simp; exact mul_nonneg hL0 hq.le
          · rw [Nat.cast_sub hpos]; simp; linarith
        have hle' : (((range (N - 1)).filter fun k => pairLB φ x N k ≤ v).card : ℚ) ≤ L * q :=
          le_trans (by exact_mod_cast hle) hNL
        push_cast
        nlinarith
      · have h0 : ((range (N - 1)).filter fun k => pairLB φ x N k ≤ v).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro k hk hkv
          exact h (le_trans (hdom k (mem_range.1 hk)) hkv)
        rw [h0]; push_cast; linarith
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hlam
      exact ⟨_, List.mem_map.2 ⟨0, by simp, rfl⟩, hdom k (List.mem_range.1 hk)⟩
  · exact cell_bulk G φ hG hφ hq hw h3 hML hN (rat_exists_nat_gt _) x hx v

/-! ## Certified slack ⇒ the real bulk list is good -/

/-- **The `T`-only certificate is sound for the real bulk list.** If the certified slack of
`buildTOnly c (lo, hi) dE` (weight `uw`, error `e`) is at least `need`, then for every real list
`x` of length `N ≤ (hi - lo) q + 1` that is top-anchored in the window (H1), the `q`-scaled pair
lower bounds `q · (2 x x' - dE)` of its interleave are `(q·need + e + 21)`-good. -/
theorem tonly_dgood (c : Mid.Ctx) (hM : 2 ≤ c.M) (hQm : Monotone c.mdl.QT)
    (hQ0 : ∀ s, 0 ≤ c.mdl.QT s)
    {lo hi dE uw e need q : ℚ} (hlh : lo < hi) (hq : 0 < q) (hqu : 1 ≤ q * uw) (he : 0 ≤ e)
    (hw : 1 ≤ (hi - lo) / c.M * q)
    (hslack : need ≤ slackPv K0 (buildTOnly c (lo, hi) dE) uw e)
    {N : ℕ} (hN : (N : ℚ) ≤ (hi - lo) * q + 1) (x : ℕ → ℚ)
    (hx : ∀ r < N, c.mdl.QT (lo + ((hi - lo) - ((N : ℚ) - 1 - r) / q)) ≤ x r) :
    DGood (q * need + e + 21)
      ((((List.range (N - 1)).map (pairLB (phiT dE) x N) : List ℚ) : Multiset ℚ).map (q * ·)) := by
  classical
  set G : ℚ → ℚ := fun s => c.mdl.QT (lo + s) with hGdef
  set w : ℚ := (hi - lo) / c.M with hwdef
  have hGm : Monotone G := fun a b h => hQm (by linarith)
  have hMpos : (0 : ℚ) < c.M := by exact_mod_cast (show 0 < c.M by omega)
  have hML : (c.M : ℚ) * w = hi - lo := by rw [hwdef]; field_simp
  have hcell := cell_bulk2 G (phiT dE) hGm (phiT_mono dE) (phiT_symm dE) hq hw hM
    (le_of_eq hML) hN x hx
  set K : Finset ℚ := (range (c.M - 1)).image (pairLB (phiT dE) (cellVal G w) c.M) with hK
  set B : ℚ → ℚ := fun v => q * w * selCount (phiT dE) G w c.M v +
    runCount (phiT dE) G w c.M v + q * w + 1 with hB
  have hBkey : ∀ v v', (∀ k ∈ K, k ≤ v ↔ k ≤ v') → B v = B v' := by
    intro v v' h
    have hs : selCount (phiT dE) G w c.M v = selCount (phiT dE) G w c.M v' := by
      unfold selCount; congr 1; apply filter_congr; intro i hi
      exact h _ (mem_image_of_mem _ hi)
    have hr : runCount (phiT dE) G w c.M v = runCount (phiT dE) G w c.M v' := by
      unfold runCount; congr 1; apply filter_congr; intro i hi
      have hi' := mem_range.1 hi
      rw [h _ (mem_image_of_mem _ hi)]
      by_cases h2 : i < 2
      · simp [h2]
      · rw [h _ (mem_image_of_mem _ (mem_range.2 (by omega : i - 2 < c.M - 1)))]
    simp only [hB, hs, hr]
  apply dgood_of_keys hq B
  · intro v
    have h := (hcell v).1
    unfold cntLe at h
    rw [hML, sub_self, mul_zero, add_zero] at h
    exact h.le
  · intro lam hlam
    apply exists_key_step B hBkey
    obtain ⟨mu, hmu, hle⟩ := (hcell 0).2 lam (Multiset.mem_coe.1 hlam)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hmu
    exact ⟨_, mem_image_of_mem _ (mem_range.2 (List.mem_range.1 hi)), hle⟩
  · intro k hk
    obtain ⟨i, hiM, rfl⟩ := mem_image.1 hk
    have hbeq := buildTOnly_eq c lo hi dE hlh hQ0
    have hit : ((pairLB (phiT dE) (cellVal G w) c.M i, w, 0) : Item) ∈
        (buildTOnly c (lo, hi) dE).items := by
      rw [hbeq]
      simp only [tItems, List.map_map]
      exact List.mem_map.2 ⟨i, List.mem_range.2 (mem_range.1 hiM), rfl⟩
    have h1 := slackPv_le K0 _ uw e hit
    rw [hbeq] at hslack
    rw [hbeq, massBelow_tonly, runsAt_tonly _ _ _ _ _ (by omega)] at h1
    simp only [K0, Nat.cast_zero, zero_mul, sub_zero] at h1
    have h0 : (0 : ℚ) ≤ (runCount (phiT dE) G w c.M (pairLB (phiT dE) (cellVal G w) c.M i) : ℚ)
      + 22 + e := by positivity
    have h3 := le_mul_of_one_le_right h0 hqu
    have h1' := le_trans hslack h1
    clear h1 hslack hit hbeq hcell
    have h2 := mul_le_mul_of_nonneg_left h1' hq.le
    set S := (selCount (phiT dE) G w c.M (pairLB (phiT dE) (cellVal G w) c.M i) : ℚ)
    set R := (runCount (phiT dE) G w c.M (pairLB (phiT dE) (cellVal G w) c.M i) : ℚ)
    set kk := pairLB (phiT dE) (cellVal G w) c.M i
    show q * w * S + R + q * w + 1 + (q * need + e + 21) ≤ q * kk
    have h4 : q * (kk - w * S - (R + 6) * uw - w - (e + 16) * uw) =
        q * kk - q * w * S - (R + 22 + e) * (q * uw) - q * w := by ring
    rw [h4] at h2
    linarith

/-! ## From a good base plus inserted demands to `GoodList` (Shift Lemma, count form) -/

/-- **Shift Lemma in count form, feeding `Assembly.GoodList`.** Demands `d < m` with rational lower
bounds `ℓ d ≤ |X d|`; the base demands (`P d`) satisfy the `Δ`-good dichotomy at every integer
threshold, the others (at most `S` of them) have `ℓ ≥ I0`, and `S ≤ Δ`, `S ≤ I0`. -/
theorem goodList_of_split {m : ℕ} {X : ℕ → Finset ℕ} {ℓ : ℕ → ℚ} (P : ℕ → Prop) [DecidablePred P]
    {Δ I0 : ℚ} {S : ℕ}
    (hℓ : ∀ d < m, ℓ d ≤ (X d).card)
    (hbase : ∀ v : ℕ, ((range m).filter (fun d => P d ∧ ℓ d ≤ v)).card = 0 ∨
      (((range m).filter (fun d => P d ∧ ℓ d ≤ v)).card : ℚ) + Δ < v + 1)
    (hins : ∀ d < m, ¬ P d → I0 ≤ ℓ d)
    (hS : ((range m).filter (fun d => ¬ P d)).card ≤ S) (hSΔ : (S : ℚ) ≤ Δ) (hSI : (S : ℚ) ≤ I0) :
    Erdos883.Assembly.GoodList m (fun d => (X d).card) := by
  classical
  intro v
  show ((range m).filter fun d => (X d).card ≤ v).card ≤ v
  set Fb := (range m).filter (fun d => P d ∧ ℓ d ≤ v)
  set Fi := (range m).filter (fun d => ¬ P d ∧ ℓ d ≤ v)
  have hsub : ((range m).filter fun d => (X d).card ≤ v) ⊆ Fb ∪ Fi := by
    intro d hd
    rw [mem_filter] at hd
    have h1 : ℓ d ≤ v := le_trans (hℓ d (mem_range.1 hd.1)) (by exact_mod_cast hd.2)
    rw [mem_union, mem_filter, mem_filter]
    by_cases hp : P d
    · exact Or.inl ⟨hd.1, hp, h1⟩
    · exact Or.inr ⟨hd.1, hp, h1⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hFi : Fi.card ≤ S :=
    (card_le_card (fun d hd => by
      rw [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩)).trans hS
  rcases Nat.eq_zero_or_pos Fi.card with h0 | hpos
  · rw [h0, add_zero] at hcard
    refine hcard.trans ?_
    rcases hbase v with hb | hb
    · rw [hb]; exact Nat.zero_le _
    · have hΔ0 : (0 : ℚ) ≤ Δ := le_trans (Nat.cast_nonneg _) hSΔ
      have : (Fb.card : ℚ) < v + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · obtain ⟨d, hd⟩ := card_pos.1 hpos
    rw [mem_filter] at hd
    have hSv : (S : ℚ) ≤ v := le_trans hSI (le_trans (hins d (mem_range.1 hd.1) hd.2.1) hd.2.2)
    have hSv' : S ≤ v := by exact_mod_cast hSv
    rcases hbase v with hb | hb
    · rw [hb] at hcard; omega
    · have hFi' : (Fi.card : ℚ) ≤ S := by exact_mod_cast hFi
      have : ((Fb.card + Fi.card : ℕ) : ℚ) < v + 1 := by push_cast; linarith
      have : Fb.card + Fi.card < v + 1 := by exact_mod_cast this
      omega

/-- The `Δ`-good dichotomy at an integer threshold for the image of a list of real bounds. -/
theorem dichotomy_of_dgood {Δ : ℚ} {f : ℕ → ℚ} {K : ℕ}
    (h : DGood Δ (((List.range K).map f : List ℚ) : Multiset ℚ)) (v : ℕ) :
    ((range K).filter (fun k => f k < (v : ℚ) + 1)).card = 0 ∨
      (((range K).filter (fun k => f k < (v : ℚ) + 1)).card : ℚ) + Δ < v + 1 := by
  have h1 := (dgood_iff_lt.1 h) ((v : ℚ) + 1)
  have e : (((((List.range K).map f : List ℚ) : Multiset ℚ)).filter (· < (v : ℚ) + 1)).card =
      ((range K).filter (fun k => f k < (v : ℚ) + 1)).card := by
    rw [← Multiset.map_coe, Multiset.filter_map, Multiset.card_map]; rfl
  rw [e] at h1
  exact h1

end Erdos883.MidSound
