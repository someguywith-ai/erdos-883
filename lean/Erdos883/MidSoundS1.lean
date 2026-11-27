import Erdos883.MidSoundGlue

/-!
# Mid-range soundness (F5), part S1: `buildWindows` in segment form

* `phiB` : the bridge-link lower bound `pos0 (3ab - d)`, monotone on all of `ℚ`.
* `fpath` : the framed path `[p] ++ IL(x) ++ [e]` as a function; `framedLBs_eq_range`.
* `segItems` : a framed segment of tagged items (ends unit-weight, interior weight `w`).
* `massBelow_seg`, `runsAt_seg` : mass, unit count and runs of lists of segments.
* `buildWindows_TU`, `buildWindows_UU0` : canonical forms.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Asym.Box Erdos883.Mid Erdos883.Cell

/-! ## The bridge lower bound -/

/-- Link lower bound `pos0 (3 a b - d)`, made monotone on all of `ℚ`. -/
def phiB (dE : ℚ) (a b : ℚ) : ℚ := max (3 * (max a 0 * max b 0) - dE) 0

lemma phiB_mono (dE : ℚ) : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → phiB dE a b ≤ phiB dE a' b' := by
  intro a a' b b' ha hb
  unfold phiB
  have h1 : max a 0 ≤ max a' 0 := max_le_max ha le_rfl
  have h2 : max b 0 ≤ max b' 0 := max_le_max hb le_rfl
  have := mul_le_mul h1 h2 (le_max_right _ _) (le_trans (le_max_right _ _) h1)
  exact max_le_max (by linarith) le_rfl

lemma phiB_symm (dE a b : ℚ) : phiB dE a b = phiB dE b a := by unfold phiB; ring_nf

lemma phiB_of_nonneg {dE a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phiB dE a b = pos0 (3 * (a * b) - dE - 0) := by
  simp [phiB, pos0, max_eq_left ha, max_eq_left hb]

lemma phiB_nonneg (dE a b : ℚ) : 0 ≤ phiB dE a b := le_max_right _ _

/-! ## Framed paths -/

/-- The framed path `p, x (ilIdx N 0), …, x (ilIdx N (N-1)), e` as a function of the position. -/
def fpath (p : ℚ) (x : ℕ → ℚ) (N : ℕ) (e : ℚ) (i : ℕ) : ℚ :=
  if i = 0 then p else if i ≤ N then x (ilIdx N (i - 1)) else e

lemma framedLBs_eq_range (φ : ℚ → ℚ → ℚ) (p : ℚ) (x : ℕ → ℚ) {N : ℕ} (hN : 1 ≤ N) (e : ℚ) :
    framedLBs φ p x N e =
      (List.range (N + 1)).map (fun i => φ (fpath p x N e i) (fpath p x N e (i + 1))) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  unfold framedLBs
  rw [List.range_succ, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.cons_append,
    List.cons.injEq]
  refine ⟨by simp [fpath], ?_⟩
  rw [show K + 1 - 1 = K by omega]
  congr 1
  · apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp, pairLB, fpath]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    simp
  · simp only [List.cons.injEq, and_true]
    simp only [fpath]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    simp

/-! ## Segments -/

/-- Tagged items of a framed segment with `L` pair items: the two ends are unit-weight and
untagged, interior item `i` has weight `w` and tag `(f, (i-1) % 2, (i-1) / 2)`. -/
def segItems (f : ℕ) (w : ℚ) (lb : ℕ → ℚ) (L : ℕ) : List (Item × Option (ℕ × ℕ × ℕ)) :=
  (List.range L).map fun i =>
    if 1 ≤ i ∧ i + 2 ≤ L then ((lb i, w, 0), some (f, (i - 1) % 2, (i - 1) / 2))
    else ((lb i, 0, 1), none)

lemma segItems_split (f : ℕ) (w : ℚ) (lb : ℕ → ℚ) {N : ℕ} (hN : 1 ≤ N) :
    segItems f w lb (N + 1) = ((lb 0, 0, 1), none) ::
      ((List.range (N - 1)).map (fun k => ((lb (k + 1), w, 0), some (f, k % 2, k / 2))) ++
        [((lb N, 0, 1), none)]) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  unfold segItems
  rw [List.range_succ, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.cons_append,
    List.cons.injEq]
  refine ⟨by simp, ?_⟩
  rw [show K + 1 - 1 = K by omega]
  congr 1
  · apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp]
    rw [if_pos (by omega)]
    simp
  · simp only [List.cons.injEq, and_true]
    rw [if_neg (by omega)]

/-! ### Mass and unit count -/

/-- Weight of a tagged item below `v`. -/
def mw (v : ℚ) (p : Item × Option (ℕ × ℕ × ℕ)) : ℚ := if p.1.1 ≤ v then p.1.2.1 else 0
/-- Unit count of a tagged item below `v`. -/
def mu (v : ℚ) (p : Item × Option (ℕ × ℕ × ℕ)) : ℕ := if p.1.1 ≤ v then p.1.2.2 else 0

lemma foldl_massB (v : ℚ) : ∀ (l : List (Item × Option (ℕ × ℕ × ℕ))) (acc : ℚ × ℕ),
    (l.map Prod.fst).foldl
      (fun acc it => if it.1 ≤ v then (acc.1 + it.2.1, acc.2 + it.2.2) else acc) acc =
      (acc.1 + (l.map (mw v)).sum, acc.2 + (l.map (mu v)).sum)
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.map_cons, List.foldl_cons, foldl_massB v l]
    simp only [List.map_cons, List.sum_cons, mw, mu]
    split_ifs <;> simp [add_assoc]

theorem massBelow_ps (ps : List (Item × Option (ℕ × ℕ × ℕ))) (D v : ℚ) :
    massBelow ⟨ps.map Prod.fst, ps.map Prod.snd, D⟩ v =
      ((ps.map (mw v)).sum, (ps.map (mu v)).sum) := by
  unfold massBelow
  rw [foldl_massB]
  simp

lemma sum_range_ite (P : ℕ → Prop) [DecidablePred P] (w : ℚ) : ∀ n : ℕ,
    ((List.range n).map (fun k => if P k then w else 0)).sum = w * ((range n).filter P).card
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite P w n, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : P n
    · rw [if_pos h, card_insert_of_notMem (by simp)]
      simp [h]; ring
    · simp [h]

lemma sum_range_ite_nat (P : ℕ → Prop) [DecidablePred P] : ∀ n : ℕ,
    ((List.range n).map (fun k => if P k then 1 else 0)).sum = ((range n).filter P).card
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite_nat P n, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : P n
    · rw [if_pos h, card_insert_of_notMem (by simp)]
      simp [h]
    · simp [h]

theorem seg_mw (f : ℕ) (w : ℚ) (lb : ℕ → ℚ) {N : ℕ} (hN : 1 ≤ N) (v : ℚ) :
    ((segItems f w lb (N + 1)).map (mw v)).sum =
      w * ((range (N - 1)).filter (fun k => lb (k + 1) ≤ v)).card := by
  rw [segItems_split f w lb hN]
  simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
    List.map_nil, List.sum_nil, mw]
  rw [← sum_range_ite (fun k => lb (k + 1) ≤ v) w (N - 1)]
  have : ∀ x : ℕ, mw v ((lb (x + 1), w, 0), some (f, x % 2, x / 2)) = if lb (x + 1) ≤ v then w else 0 :=
    fun x => rfl
  simp only [Function.comp_def, this]
  split_ifs <;> simp

theorem seg_mu (f : ℕ) (w : ℚ) (lb : ℕ → ℚ) {N : ℕ} (hN : 1 ≤ N) (v : ℚ) :
    ((segItems f w lb (N + 1)).map (mu v)).sum =
      (if lb 0 ≤ v then 1 else 0) + (if lb N ≤ v then 1 else 0) := by
  rw [segItems_split f w lb hN]
  simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
    List.map_nil, List.sum_nil, mu]
  have : ((List.range (N - 1)).map (mu v ∘ fun k => ((lb (k + 1), w, 0), some (f, k % 2, k / 2)))).sum
      = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    simp [mu]
  rw [this]
  split_ifs <;> simp

/-! ### Orientation, framed lower bounds -/

/-- Optional reversal. -/
def rv {α : Type*} (o : Bool) (l : List α) : List α := if o then l.reverse else l

lemma sum_rv {o : Bool} (l : List ℚ) : (rv o l).sum = l.sum := by
  unfold rv; split_ifs <;> simp

lemma sum_rv_nat {o : Bool} (l : List ℕ) : (rv o l).sum = l.sum := by
  unfold rv; split_ifs <;> simp

lemma map_rv {α β : Type*} (o : Bool) (g : α → β) (l : List α) : (rv o l).map g = rv o (l.map g) := by
  unfold rv; split_ifs <;> simp

/-- Pair lower bounds along a framed path. -/
def flb (φ : ℚ → ℚ → ℚ) (p : ℚ) (x : ℕ → ℚ) (M : ℕ) (e : ℚ) (i : ℕ) : ℚ :=
  φ (fpath p x M e i) (fpath p x M e (i + 1))

lemma flb_succ (φ : ℚ → ℚ → ℚ) (p : ℚ) (x : ℕ → ℚ) {M k : ℕ} (e : ℚ) (hk : k + 1 < M) :
    flb φ p x M e (k + 1) = pairLB φ x M k := by
  unfold flb fpath pairLB
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  simp

lemma flb_zero (φ : ℚ → ℚ → ℚ) (p : ℚ) (x : ℕ → ℚ) {M : ℕ} (e : ℚ) (hM : 1 ≤ M) :
    flb φ p x M e 0 = φ p (x (ilIdx M 0)) := by
  unfold flb fpath
  rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]

lemma flb_last (φ : ℚ → ℚ → ℚ) (p : ℚ) (x : ℕ → ℚ) {M : ℕ} (e : ℚ) (hM : 1 ≤ M) :
    flb φ p x M e M = φ (x (ilIdx M (M - 1))) e := by
  unfold flb fpath
  rw [if_neg (by omega), if_pos le_rfl, if_neg (by omega), if_neg (by omega)]

lemma framedLBs_eq_flb (φ : ℚ → ℚ → ℚ) (p : ℚ) (x : ℕ → ℚ) {N : ℕ} (hN : 1 ≤ N) (e : ℚ) :
    framedLBs φ p x N e = (List.range (N + 1)).map (flb φ p x N e) :=
  framedLBs_eq_range φ p x hN e

/-- Mass of a (possibly reversed) framed segment of model cells. -/
theorem seg_mass (f : ℕ) (w : ℚ) (o : Bool) (φ : ℚ → ℚ → ℚ) (G : ℚ → ℚ) (p e : ℚ) {M : ℕ}
    (hM : 1 ≤ M) (v : ℚ) :
    ((rv o (segItems f w (flb φ p (cellVal G w) M e) (M + 1))).map (mw v)).sum =
      w * selCount φ G w M v := by
  rw [map_rv, sum_rv, seg_mw f w _ hM]
  unfold selCount
  congr 2
  congr 1
  apply filter_congr
  intro k hk
  rw [mem_range] at hk
  rw [flb_succ φ p _ e (by omega)]

/-- Unit count of a (possibly reversed) framed segment. -/
theorem seg_units (f : ℕ) (w : ℚ) (o : Bool) (φ : ℚ → ℚ → ℚ) (G : ℚ → ℚ) (p e : ℚ) {M : ℕ}
    (hM : 1 ≤ M) (v : ℚ) :
    ((rv o (segItems f w (flb φ p (cellVal G w) M e) (M + 1))).map (mu v)).sum =
      (if φ p (cellVal G w (ilIdx M 0)) ≤ v then 1 else 0) +
        (if φ (cellVal G w (ilIdx M (M - 1))) e ≤ v then 1 else 0) := by
  rw [map_rv, sum_rv_nat, seg_mu f w _ hM, flb_zero φ p _ e hM, flb_last φ p _ e hM]

/-! ### Chains and runs -/

lemma chainPairs_append (l1 l2 : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ) :
    chainPairs (l1 ++ l2) ch = chainPairs l1 ch ++ chainPairs l2 ch := by
  unfold chainPairs
  rw [List.filterMap_append, List.filter_append, List.map_append]

lemma chainPairs_cons_none (it : Item) (l : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ) :
    chainPairs ((it, none) :: l) ch = chainPairs l ch := by
  unfold chainPairs
  simp

lemma chainPairs_seg (f : ℕ) (w : ℚ) (lb : ℕ → ℚ) {N : ℕ} (hN : 1 ≤ N) (c : ℕ) (hc : c ≤ 1) :
    chainPairs (segItems f w lb (N + 1)) (f, c) =
      (List.range ((N - c) / 2)).map fun a => (a, lb (2 * a + c + 1)) := by
  rw [segItems_split f w lb hN, chainPairs_cons_none, chainPairs_append,
    chainPairs_bulk f c (N - 1) hc (fun k => (lb (k + 1), w, 0))]
  have e1 : chainPairs [((lb N, (0 : ℚ), 1), (none : Option (ℕ × ℕ × ℕ)))] (f, c) = [] := by
    unfold chainPairs; simp
  rw [e1, List.append_nil, show (N - 1 + 1 - c) / 2 = (N - c) / 2 by omega]

lemma chainPairs_seg_other (f f' : ℕ) (hf : f' ≠ f) (w : ℚ) (lb : ℕ → ℚ) (L : ℕ) (c : ℕ) :
    chainPairs (segItems f w lb L) (f', c) = [] := by
  unfold chainPairs segItems
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  rw [List.mem_filterMap] at hp
  obtain ⟨a, ha, he⟩ := hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  split_ifs at he with h
  · simp only [Option.some.injEq] at he
    subst he
    simp [Prod.ext_iff, Ne.symm hf]

lemma chainPairs_rv (o : Bool) (l : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ) :
    chainPairs (rv o l) ch = rv o (chainPairs l ch) := by
  unfold rv; split_ifs
  · exact chainPairs_reverse l ch
  · rfl

/-- The sorted chain list consumed by `runsChain`. -/
def chainSorted (ps : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ) : List ℚ :=
  ((chainPairs ps ch).insertionSort (fun x y => x.1 ≤ y.1)).map Prod.snd

lemma insertionSort_rv_range (o : Bool) (A : ℕ) (μ : ℕ → ℚ) :
    (rv o ((List.range A).map fun a => (a, μ a))).insertionSort (fun x y => x.1 ≤ y.1) =
      (List.range A).map fun a => (a, μ a) := by
  unfold rv; split_ifs
  · rw [insertionSort_of_dec, List.reverse_reverse]
    rw [List.pairwise_reverse, List.pairwise_map]
    exact List.pairwise_lt_range
  · rw [insertionSort_of_inc]
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => le_of_lt h)

theorem chainSorted_seg (f : ℕ) (w : ℚ) (o : Bool) (lb : ℕ → ℚ) {N : ℕ} (hN : 1 ≤ N) (c : ℕ)
    (hc : c ≤ 1) :
    chainSorted (rv o (segItems f w lb (N + 1))) (f, c) =
      (List.range ((N - c) / 2)).map fun a => lb (2 * a + c + 1) := by
  unfold chainSorted
  rw [chainPairs_rv, chainPairs_seg f w lb hN c hc, insertionSort_rv_range]
  simp [List.map_map, Function.comp_def]

lemma chainSorted_append_right (l1 l2 : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ)
    (h : chainPairs l2 ch = []) : chainSorted (l1 ++ l2) ch = chainSorted l1 ch := by
  unfold chainSorted; rw [chainPairs_append, h, List.append_nil]

lemma chainSorted_append_left (l1 l2 : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ)
    (h : chainPairs l1 ch = []) : chainSorted (l1 ++ l2) ch = chainSorted l2 ch := by
  unfold chainSorted; rw [chainPairs_append, h, List.nil_append]

lemma chainSorted_nil (ch : ℕ × ℕ) : chainSorted [] ch = [] := rfl

theorem runsAt_ps (ps : List (Item × Option (ℕ × ℕ × ℕ))) (D v : ℚ) :
    runsAt ⟨ps.map Prod.fst, ps.map Prod.snd, D⟩ v =
      runsChain v (chainSorted ps (0, 0)) none + runsChain v (chainSorted ps (0, 1)) none +
      runsChain v (chainSorted ps (1, 0)) none + runsChain v (chainSorted ps (1, 1)) none := by
  rw [runsAt_eq]
  simp only [chains, List.foldl_cons, List.foldl_nil, chainL_eq, zip_fst_snd, zero_add]
  rfl

/-- Runs of the family `f` of a framed segment of model cells. -/
theorem seg_runs (f : ℕ) (w : ℚ) (o : Bool) (φ : ℚ → ℚ → ℚ) (G : ℚ → ℚ) (p e : ℚ) {M : ℕ}
    (hM : 1 ≤ M) (v : ℚ) :
    runsChain v (chainSorted (rv o (segItems f w (flb φ p (cellVal G w) M e) (M + 1))) (f, 0)) none +
      runsChain v (chainSorted (rv o (segItems f w (flb φ p (cellVal G w) M e) (M + 1))) (f, 1)) none
      = runCount φ G w M v := by
  rw [chainSorted_seg f w o _ hM 0 (by omega), chainSorted_seg f w o _ hM 1 (by omega),
    runCount_eq_chains φ G w hM, runsChain_chain, runsChain_chain]
  have e0 : (M - 0) / 2 = M / 2 := by omega
  rw [e0]
  congr 3
  · apply filter_congr; intro a ha; rw [mem_range] at ha
    rw [show 2 * a + 0 + 1 = 2 * a + 1 by ring, flb_succ φ p _ e (by omega)]
  · apply filter_congr; intro a ha; rw [mem_range] at ha
    rw [flb_succ φ p _ e (by omega)]

/-! ## `buildWindows`, unfolded -/

def bpathOf (rs : ℚ) (bx : List ℚ) : List ℚ × ℚ :=
  if 2 ≤ bx.length then ([rs] ++ iseq bx.dropLast ++ [bx.getLastD 0], bx.getLastD 0)
  else if bx.length = 1 then ([rs, bx.getD 0 0], bx.getD 0 0)
  else ([rs], rs)

def bItemsOf (bpath : List ℚ) (dE dS bw : ℚ) : List (Item × Option (ℕ × ℕ × ℕ)) :=
  let pp := List.zipWith (· * ·) bpath bpath.tail
  let L := pp.length
  let bitems : List (Item × Option (ℕ × ℕ × ℕ)) :=
    (List.range L).map fun i =>
      let pr := pp.getD i 0
      let lb := pos0 (3 * pr - dE - dS)
      let isEnd := i = 0 ∨ (i = L - 1 ∧ L > 1)
      let it : Item := if isEnd ∨ bw = 0 then (lb, 0, 1) else (lb, bw, 0)
      let tg := if 1 ≤ i ∧ i + 2 ≤ L then some (0, (i - 1) % 2, (i - 1) / 2) else none
      (it, tg)
  if bpath.length > 1 then bitems else []

def tItemsOf (sq : List ℚ) (dE tw : ℚ) (orient : Bool) (Ls : ℕ) : List (Item × Option (ℕ × ℕ × ℕ)) :=
  let pe := List.zipWith (· * ·) sq sq.tail
  let Lt := pe.length
  (List.range Lt).map fun i =>
    let pr := pe.getD i 0
    let lb := 2 * pr - dE
    if i = 0 ∨ i = Lt - 1 then ((lb, 0, 1), none)
    else
      let ii := if orient then (Ls - 2) - (i - 1) else i - 1
      ((lb, tw, 0), some (1, ii % 2, ii / 2))

theorem buildWindows_unfold_TU (cb ct : Mid.Ctx) (rs p : ℚ) (o : Bool) (bwin twin : ℚ × ℚ) (d : ℚ) :
  buildWindows cb ct rs p o bwin (some twin) d 0 false =
    ⟨(bItemsOf (bpathOf rs (cb.cells cb.mdl.QU bwin.1 bwin.2).1).1 d 0 (cb.cells cb.mdl.QU bwin.1 bwin.2).2 ++
      tItemsOf ([p] ++ (if o then (iseq (ct.cells ct.mdl.QT twin.1 twin.2).1).reverse
          else iseq (ct.cells ct.mdl.QT twin.1 twin.2).1) ++ [(bpathOf rs (cb.cells cb.mdl.QU bwin.1 bwin.2).1).2])
        d (ct.cells ct.mdl.QT twin.1 twin.2).2 o (iseq (ct.cells ct.mdl.QT twin.1 twin.2).1).length).map Prod.fst,
     (bItemsOf (bpathOf rs (cb.cells cb.mdl.QU bwin.1 bwin.2).1).1 d 0 (cb.cells cb.mdl.QU bwin.1 bwin.2).2 ++
      tItemsOf ([p] ++ (if o then (iseq (ct.cells ct.mdl.QT twin.1 twin.2).1).reverse
          else iseq (ct.cells ct.mdl.QT twin.1 twin.2).1) ++ [(bpathOf rs (cb.cells cb.mdl.QU bwin.1 bwin.2).1).2])
        d (ct.cells ct.mdl.QT twin.1 twin.2).2 o (iseq (ct.cells ct.mdl.QT twin.1 twin.2).1).length).map Prod.snd,
     2 * (bwin.2 - bwin.1) / cb.M + (twin.2 - twin.1) / ct.M⟩ := by
  rfl

theorem buildWindows_unfold_UU0 (cb ct : Mid.Ctx) (rs p : ℚ) (bwin : ℚ × ℚ) (d : ℚ) :
  buildWindows cb ct rs p false bwin none d 0 true =
    ⟨(bItemsOf ([p] ++ iseq (cb.cells cb.mdl.QU bwin.1 bwin.2).1 ++ [rs]) d 0 (cb.cells cb.mdl.QU bwin.1 bwin.2).2 ++ []).map Prod.fst,
     (bItemsOf ([p] ++ iseq (cb.cells cb.mdl.QU bwin.1 bwin.2).1 ++ [rs]) d 0 (cb.cells cb.mdl.QU bwin.1 bwin.2).2 ++ []).map Prod.snd,
     (bwin.2 - bwin.1) / cb.M + 0 / ct.M⟩ := by
  rfl

/-! ## Generic list facts -/

lemma zipWith_tail_length (l : List ℚ) : (List.zipWith (· * ·) l l.tail).length = l.length - 1 := by
  simp

lemma zipWith_tail_getD (l : List ℚ) {i : ℕ} (hi : i + 1 < l.length) :
    (List.zipWith (· * ·) l l.tail).getD i 0 = l.getD i 0 * l.getD (i + 1) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith, List.getElem_tail,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]

lemma iseq_getD (g : ℕ → ℚ) {N k : ℕ} (hk : k < N) :
    (iseq ((List.range N).map g)).getD k 0 = g (ilIdx N k) := by
  unfold iseq
  rw [List.getD_eq_getElem?_getD]
  simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [List.getD_eq_getElem?_getD]
  simp [ilIdx_lt hk]

lemma iseq_length (l : List ℚ) : (iseq l).length = l.length := by simp [iseq]

lemma getD_frame (a b : ℚ) (l : List ℚ) (x : ℕ → ℚ) {N : ℕ} (hl : l.length = N)
    (hx : ∀ k < N, l.getD k 0 = x (ilIdx N k)) {i : ℕ} (hi : i ≤ N + 1) :
    (a :: (l ++ [b])).getD i 0 = fpath a x N b i := by
  unfold fpath
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [if_neg (by omega), List.getD_cons_succ]
  by_cases hk : k < N
  · rw [if_pos (by omega), List.getD_append _ _ _ _ (by rw [hl]; omega), show k + 1 - 1 = k by omega, hx k hk]
  · have hkN : k = N := by omega
    subst hkN
    rw [if_neg (by omega), List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
    simp

lemma pathSeg_getD (a b : ℚ) (x : ℕ → ℚ) {N : ℕ} (g : ℕ → ℚ) (hg : ∀ k < N, g k = x k) {i : ℕ}
    (hi : i ≤ N + 1) :
    (a :: (iseq ((List.range N).map g) ++ [b])).getD i 0 = fpath a x N b i :=
  getD_frame a b _ x (by simp [iseq]) (fun k hk => by
    rw [iseq_getD g hk, hg _ (ilIdx_lt hk)]) hi

lemma getD_reverse' (l : List ℚ) {k : ℕ} (hk : k < l.length) :
    l.reverse.getD k 0 = l.getD (l.length - 1 - k) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getD_eq_getElem _ _ (by omega)]

/-! ## Items of the evaluator as segments -/

theorem bItemsOf_eq (P : List ℚ) (dE bw : ℚ) {L : ℕ} (hlen : P.length = L + 1) (hL : 1 ≤ L)
    (hbw : bw ≠ 0) :
    bItemsOf P dE 0 bw =
      segItems 0 bw (fun i => pos0 (3 * (P.getD i 0 * P.getD (i + 1) 0) - dE - 0)) L := by
  unfold bItemsOf segItems
  simp only
  rw [if_pos (by omega), zipWith_tail_length, hlen, Nat.add_sub_cancel]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [zipWith_tail_getD P (by omega)]
  by_cases h : 1 ≤ i ∧ i + 2 ≤ L
  · have hend : ¬((i = 0 ∨ i = L - 1 ∧ L > 1) ∨ bw = 0) := by
      rintro ((h0 | ⟨h0, -⟩) | h0)
      · omega
      · omega
      · exact hbw h0
    rw [if_pos h, if_neg hend, if_pos h]
  · have hend : (i = 0 ∨ i = L - 1 ∧ L > 1) ∨ bw = 0 := Or.inl (by omega)
    rw [if_neg h, if_pos hend, if_neg h]

theorem tItemsOf_fwd (sq : List ℚ) (dE tw : ℚ) (Ls : ℕ) {L : ℕ} (hlen : sq.length = L + 1)
    (hL : 2 ≤ L) :
    tItemsOf sq dE tw false Ls =
      segItems 1 tw (fun i => 2 * (sq.getD i 0 * sq.getD (i + 1) 0) - dE) L := by
  unfold tItemsOf segItems
  simp only
  rw [zipWith_tail_length, hlen, Nat.add_sub_cancel]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [zipWith_tail_getD sq (by omega)]
  by_cases h : 1 ≤ i ∧ i + 2 ≤ L
  · rw [if_neg (by omega), if_pos h]; simp
  · rw [if_pos (by omega), if_neg h]

theorem tItemsOf_rev (sq : List ℚ) (dE tw : ℚ) {L : ℕ} (hlen : sq.length = L + 1)
    (hL : 2 ≤ L) :
    tItemsOf sq dE tw true (L - 1) =
      (segItems 1 tw (fun i => 2 * (sq.reverse.getD i 0 * sq.reverse.getD (i + 1) 0) - dE) L).reverse := by
  unfold tItemsOf segItems
  simp only [if_true]
  rw [zipWith_tail_length, hlen, Nat.add_sub_cancel]
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [zipWith_tail_getD sq (by omega), getD_reverse' sq (by omega), getD_reverse' sq (by omega),
    hlen]
  have e1 : L + 1 - 1 - (L - 1 - i) = i + 1 := by omega
  have e2 : L + 1 - 1 - (L - 1 - i + 1) = i := by omega
  rw [e1, e2, mul_comm (sq.getD (i + 1) 0)]
  by_cases h : 1 ≤ L - 1 - i ∧ L - 1 - i + 2 ≤ L
  · rw [if_neg (by omega), if_pos h]
    simp only [Prod.mk.injEq, Option.some.injEq, true_and]
    constructor <;> congr 1 <;> omega
  · rw [if_pos (by omega), if_neg h]


/-! ## Canonical forms with explicit cells -/

lemma segItems_congr (f : ℕ) (w : ℚ) {lb lb' : ℕ → ℚ} (L : ℕ) (h : ∀ i < L, lb i = lb' i) :
    segItems f w lb L = segItems f w lb' L := by
  unfold segItems
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.1 hi)]

lemma fpath_nonneg {p e : ℚ} {x : ℕ → ℚ} {N : ℕ} (hp : 0 ≤ p) (he : 0 ≤ e) (hx : ∀ k, 0 ≤ x k)
    (i : ℕ) : 0 ≤ fpath p x N e i := by
  unfold fpath; split_ifs
  · exact hp
  · exact hx _
  · exact he

lemma bpathOf_cells (rs : ℚ) (g : ℕ → ℚ) {M : ℕ} (hM : 2 ≤ M) :
    bpathOf rs ((List.range M).map g) =
      (rs :: (iseq ((List.range (M - 1)).map g) ++ [g (M - 1)]), g (M - 1)) := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  unfold bpathOf
  rw [if_pos (by simp; omega)]
  rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]
  simp

/-- The bridge segment (TU / UU, shape (B)). -/
theorem bseg_eq (cb : Mid.Ctx) (rs : ℚ) (bwin : ℚ × ℚ) (d : ℚ) (hb : bwin.1 < bwin.2)
    (hM : 2 ≤ cb.M) (hQ : ∀ s, 0 ≤ cb.mdl.QU s) (hrs : 0 ≤ rs) :
    bItemsOf (bpathOf rs (cb.cells cb.mdl.QU bwin.1 bwin.2).1).1 d 0
        (cb.cells cb.mdl.QU bwin.1 bwin.2).2 =
      segItems 0 ((bwin.2 - bwin.1) / cb.M)
        (flb (phiB d) rs (cellVal (fun s => cb.mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / cb.M))
          (cb.M - 1) (cellVal (fun s => cb.mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / cb.M) (cb.M - 1)))
        (cb.M - 1 + 1) ∧
    (bpathOf rs (cb.cells cb.mdl.QU bwin.1 bwin.2).1).2 =
      cellVal (fun s => cb.mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / cb.M) (cb.M - 1) := by
  set w := (bwin.2 - bwin.1) / cb.M with hw
  set c := cellVal (fun s => cb.mdl.QU (bwin.1 + s)) w with hc
  have hMpos : (0 : ℚ) < cb.M := by exact_mod_cast (show 0 < cb.M by omega)
  have hw0 : w ≠ 0 := by rw [hw]; exact (div_pos (by linarith) hMpos).ne'
  have hg : ∀ k : ℕ, cb.mdl.QU (bwin.1 + w * (k : ℚ)) = c k := fun k => by
    rw [hc]; unfold cellVal; rw [mul_comm]
  rw [cells_eq cb cb.mdl.QU hb, ← hw]
  simp only
  rw [bpathOf_cells rs _ hM]
  refine ⟨?_, hg _⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => hQ _
  rw [bItemsOf_eq _ d w (L := cb.M - 1 + 1) (by simp [iseq]) (by omega) hw0]
  apply segItems_congr
  intro i hi
  rw [pathSeg_getD rs _ c _ (fun k _ => hg k) (by omega),
    pathSeg_getD rs _ c _ (fun k _ => hg k) (by omega), hg]
  unfold flb
  rw [phiB_of_nonneg (fpath_nonneg hrs (hc0 _) hc0 _) (fpath_nonneg hrs (hc0 _) hc0 _)]

/-- The framed bridge segment of UU0 (`[p] ++ IL(cells) ++ [rs]`). -/
theorem bseg0_eq (cb : Mid.Ctx) (rs p : ℚ) (bwin : ℚ × ℚ) (d : ℚ) (hb : bwin.1 < bwin.2)
    (hM : 2 ≤ cb.M) (hQ : ∀ s, 0 ≤ cb.mdl.QU s) (hrs : 0 ≤ rs) (hp : 0 ≤ p) :
    bItemsOf ([p] ++ iseq (cb.cells cb.mdl.QU bwin.1 bwin.2).1 ++ [rs]) d 0
        (cb.cells cb.mdl.QU bwin.1 bwin.2).2 =
      segItems 0 ((bwin.2 - bwin.1) / cb.M)
        (flb (phiB d) p (cellVal (fun s => cb.mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / cb.M))
          cb.M rs) (cb.M + 1) := by
  set w := (bwin.2 - bwin.1) / cb.M with hw
  set c := cellVal (fun s => cb.mdl.QU (bwin.1 + s)) w with hc
  have hMpos : (0 : ℚ) < cb.M := by exact_mod_cast (show 0 < cb.M by omega)
  have hw0 : w ≠ 0 := by rw [hw]; exact (div_pos (by linarith) hMpos).ne'
  have hg : ∀ k : ℕ, cb.mdl.QU (bwin.1 + w * (k : ℚ)) = c k := fun k => by
    rw [hc]; unfold cellVal; rw [mul_comm]
  rw [cells_eq cb cb.mdl.QU hb, ← hw]
  simp only [List.cons_append, List.nil_append]
  have hc0 : ∀ k, 0 ≤ c k := fun k => hQ _
  rw [bItemsOf_eq _ d w (L := cb.M + 1) (by simp [iseq]) (by omega) hw0]
  apply segItems_congr
  intro i hi
  rw [pathSeg_getD p _ c _ (fun k _ => hg k) (by omega),
    pathSeg_getD p _ c _ (fun k _ => hg k) (by omega)]
  unfold flb
  rw [phiB_of_nonneg (fpath_nonneg hp hrs hc0 _) (fpath_nonneg hp hrs hc0 _)]

/-- The `T`-block segment, both orientations. -/
theorem tseg_eq (ct : Mid.Ctx) (p bend : ℚ) (o : Bool) (twin : ℚ × ℚ) (d : ℚ)
    (ht : twin.1 < twin.2) (hM : 2 ≤ ct.M) (hQ : ∀ s, 0 ≤ ct.mdl.QT s) (hp : 0 ≤ p)
    (hbend : 0 ≤ bend) :
    tItemsOf ([p] ++ (if o then (iseq (ct.cells ct.mdl.QT twin.1 twin.2).1).reverse
          else iseq (ct.cells ct.mdl.QT twin.1 twin.2).1) ++ [bend])
        d (ct.cells ct.mdl.QT twin.1 twin.2).2 o (iseq (ct.cells ct.mdl.QT twin.1 twin.2).1).length =
      rv o (segItems 1 ((twin.2 - twin.1) / ct.M)
        (flb (phiT d) (if o then bend else p)
          (cellVal (fun s => ct.mdl.QT (twin.1 + s)) ((twin.2 - twin.1) / ct.M)) ct.M
          (if o then p else bend)) (ct.M + 1)) := by
  set w := (twin.2 - twin.1) / ct.M with hw
  set c := cellVal (fun s => ct.mdl.QT (twin.1 + s)) w with hc
  have hg : ∀ k : ℕ, ct.mdl.QT (twin.1 + w * (k : ℚ)) = c k := fun k => by
    rw [hc]; unfold cellVal; rw [mul_comm]
  have hc0 : ∀ k, 0 ≤ c k := fun k => hQ _
  rw [cells_eq ct ct.mdl.QT ht, ← hw]
  simp only
  have hlen : (iseq ((List.range ct.M).map fun i : ℕ => ct.mdl.QT (twin.1 + w * (i : ℚ)))).length
      = ct.M := by simp [iseq]
  cases o
  · simp only [Bool.false_eq_true, if_false, rv, List.cons_append, List.nil_append]
    rw [tItemsOf_fwd _ d w _ (L := ct.M + 1) (by simp [iseq]) (by omega)]
    apply segItems_congr
    intro i hi
    rw [pathSeg_getD p _ c _ (fun k _ => hg k) (by omega),
      pathSeg_getD p _ c _ (fun k _ => hg k) (by omega)]
    unfold flb
    rw [phiT_of_nonneg (fpath_nonneg hp hbend hc0 _) (fpath_nonneg hp hbend hc0 _)]
  · simp only [if_true, rv]
    have hr := tItemsOf_rev ([p] ++ (iseq ((List.range ct.M).map fun i : ℕ =>
        ct.mdl.QT (twin.1 + w * (i : ℚ)))).reverse ++ [bend]) d w (L := ct.M + 1)
        (by simp [iseq]) (by omega)
    rw [Nat.add_sub_cancel] at hr
    rw [hlen, hr]
    congr 1
    have hrev : ([p] ++ (iseq ((List.range ct.M).map fun i : ℕ =>
        ct.mdl.QT (twin.1 + w * (i : ℚ)))).reverse ++ [bend]).reverse =
        bend :: (iseq ((List.range ct.M).map fun i : ℕ => ct.mdl.QT (twin.1 + w * (i : ℚ))) ++ [p]) := by
      simp
    rw [hrev]
    apply segItems_congr
    intro i hi
    rw [pathSeg_getD bend _ c _ (fun k _ => hg k) (by omega),
      pathSeg_getD bend _ c _ (fun k _ => hg k) (by omega)]
    unfold flb
    rw [phiT_of_nonneg (fpath_nonneg hbend hp hc0 _) (fpath_nonneg hbend hp hc0 _)]

end Erdos883.MidSound
