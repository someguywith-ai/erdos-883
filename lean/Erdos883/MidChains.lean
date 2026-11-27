import Erdos883.MidFast

/-!
# Mid range: the run chains of the evaluator are the pair chains of the windows (F1)

Glue requested by F2 (`agents/f2/STATEMENTS.txt`, "GLUE TO THE EVALUATOR"): the chain list that
`Box.runsAt` extracts (filterMap on the tags, filter on `(family, parity)`, `insertionSort` by
position, `map Prod.snd`) is exactly `(List.range A_c).map (fun a => LB(pair 2a+c))`.

* `chainPairs` : the list before sorting (literally the expression inside `runsAt`/`chainL`).
* `chainPairs_interior` : for a list of `L` pair-items tagged as in `buildExplicit` /
  `buildWindows` / `buildTOnly` (interior items `1 ≤ i ≤ L-2` get tag
  `(f, (i-1) % 2, (i-1) / 2)`, the end items none), the `(f, c)`-chain (`c ≤ 1`) before sorting is
  `(range ((L - 1 - c) / 2)).map (fun a => (a, lb (2a + c + 1)))`.
* `chainPairs_bulk` : the same for the bulk shape (`buildTOnly`: all `n` items tagged
  `(f, i % 2, i / 2)`): `(range ((n + 1 - c) / 2)).map (fun a => (a, lb (2a + c)))`.
* `insertionSort_of_inc` / `insertionSort_of_dec` : sorting a list with increasing (resp.
  strictly decreasing) positions is the identity (resp. the reversal).
* **`chain_interior`, `chain_bulk`** : the sorted chain as consumed by `runsChain`, i.e.
  `F2`'s `(List.range A_c).map (pair LB (2a+c))` (`A_0 = M/2`, `A_1 = (M-1)/2` for `M-1` pairs).
-/

namespace Erdos883.Mid

open Erdos883.Asym.Box

/-- The `(family, parity) = ch` chain of a tagged item list, before sorting: `(position, LB)`. -/
def chainPairs (ps : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ) : List (ℕ × ℚ) :=
  ((ps.filterMap fun (it, tg) =>
      match tg with
      | some (f, par, pos) => some ((f, par), pos, it.1)
      | none => none).filter (fun p => p.1 = ch)).map (fun p => (p.2.1, p.2.2))

/-- `chainL` (the chain list of `runsAt`) is the sorted `chainPairs`. -/
theorem chainL_eq (b : Built) (ch : ℕ × ℕ) :
    chainL b ch = ((chainPairs (b.items.zip b.tags) ch).insertionSort
      (fun x y => x.1 ≤ y.1)).map Prod.snd := rfl

/-! ## Sorting -/

theorem insertionSort_of_inc {l : List (ℕ × ℚ)} (h : l.Pairwise (fun x y => x.1 ≤ y.1)) :
    l.insertionSort (fun x y => x.1 ≤ y.1) = l := h.insertionSort_eq

theorem insertionSort_of_dec : ∀ {l : List (ℕ × ℚ)}, l.Pairwise (fun x y => y.1 < x.1) →
    l.insertionSort (fun x y => x.1 ≤ y.1) = l.reverse
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [List.insertionSort_cons, insertionSort_of_dec h.2, List.reverse_cons]
    have hlt : ∀ b ∈ l.reverse, b.1 < a.1 := fun b hb => h.1 b (List.mem_reverse.1 hb)
    clear h
    generalize l.reverse = r at hlt ⊢
    induction r with
    | nil => rfl
    | cons b r ih =>
      have hb := hlt b (by simp)
      rw [List.orderedInsert_of_not_le _ _ (by omega)]
      rw [ih (fun c hc => hlt c (by simp [hc]))]
      rfl

/-! ## Extraction -/

lemma filterMap_tag_some {f : ℕ} (lb : ℕ → ℚ) (it : ℕ → Item) (t : ℕ × ℕ × ℕ) (i : ℕ) :
    (match ((it i, (some t : Option (ℕ × ℕ × ℕ))) : Item × Option (ℕ × ℕ × ℕ)) with
      | (it, tg) => match tg with
        | some (f, par, pos) => some ((f, par), pos, it.1)
        | none => (none : Option ((ℕ × ℕ) × ℕ × ℚ))) = some ((t.1, t.2.1), t.2.2, (it i).1) := rfl

/-- The bulk chain: `n` items, item `i` tagged `(f, i % 2, i / 2)`. -/
theorem chainPairs_bulk (f c n : ℕ) (hc : c ≤ 1) (it : ℕ → Item) :
    chainPairs ((List.range n).map fun i => (it i, some (f, i % 2, i / 2))) (f, c) =
      (List.range ((n + 1 - c) / 2)).map fun a => (a, (it (2 * a + c)).1) := by
  induction n with
  | zero => simp [chainPairs]; omega
  | succ n ih =>
    unfold chainPairs at ih ⊢
    rw [List.range_succ, List.map_append, List.filterMap_append, List.filter_append,
      List.map_append, ih]
    simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
      List.filter_cons, List.filter_nil]
    by_cases hn : n % 2 = c
    · have e1 : (n + 1 + 1 - c) / 2 = (n + 1 - c) / 2 + 1 := by omega
      rw [e1, List.range_succ, List.map_append]
      simp only [Prod.mk.injEq, true_and, hn, decide_true, if_true, List.map_cons, List.map_nil]
      have e2 : n / 2 = (n + 1 - c) / 2 := by omega
      have e3 : n = 2 * ((n + 1 - c) / 2) + c := by omega
      rw [e2]; congr 3; exact congrArg (fun k => (it k).1) e3
    · have e1 : (n + 1 + 1 - c) / 2 = (n + 1 - c) / 2 := by omega
      rw [e1]
      simp [hn]

/-- The interior chain: `L` items, item `i` tagged `(f, (i-1) % 2, (i-1) / 2)` iff
`1 ≤ i ≤ L - 2` (`buildExplicit`, `buildWindows`). -/
theorem chainPairs_interior (f c L : ℕ) (hc : c ≤ 1) (it : ℕ → Item) :
    chainPairs ((List.range L).map fun i =>
        (it i, if 1 ≤ i ∧ i + 2 ≤ L then some (f, (i - 1) % 2, (i - 1) / 2) else none)) (f, c) =
      (List.range ((L - 1 - c) / 2)).map fun a => (a, (it (2 * a + c + 1)).1) := by
  rcases Nat.lt_or_ge L 2 with hL | hL
  · interval_cases L <;> simp [chainPairs] <;> omega
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  -- drop the two end items and shift
  have hsplit : List.range (n + 2) = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := by
    rw [List.range_succ, List.range_succ_eq_map]; simp [List.map_append, List.range_succ]
  have key : chainPairs ((List.range (n + 2)).map fun i =>
        (it i, if 1 ≤ i ∧ i + 2 ≤ n + 2 then some (f, (i - 1) % 2, (i - 1) / 2) else none)) (f, c) =
      chainPairs ((List.range n).map fun k => (it (k + 1), some (f, k % 2, k / 2))) (f, c) := by
    rw [hsplit]
    unfold chainPairs
    simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.filterMap_cons,
      List.filterMap_append, List.filterMap_nil]
    simp only [show ¬ (1 ≤ 0 ∧ 0 + 2 ≤ n + 2) by omega, show ¬ (1 ≤ n + 1 ∧ n + 1 + 2 ≤ n + 2) by omega,
      if_false, List.append_nil]
    congr 2
    rw [List.filterMap_map, List.filterMap_map]
    apply List.filterMap_congr
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp, show 1 ≤ k + 1 ∧ k + 1 + 2 ≤ n + 2 by omega, if_true, Nat.add_sub_cancel]
    simp
  rw [key, chainPairs_bulk f c n hc (fun k => it (k + 1))]
  have : (n + 1 - c) / 2 = (n + 2 - 1 - c) / 2 := by omega
  rw [this]

/-- **The bulk chain as consumed by `runsChain`.** -/
theorem chain_bulk (f c n : ℕ) (hc : c ≤ 1) (it : ℕ → Item) :
    ((chainPairs ((List.range n).map fun i => (it i, some (f, i % 2, i / 2))) (f, c)).insertionSort
      (fun x y => x.1 ≤ y.1)).map Prod.snd =
      (List.range ((n + 1 - c) / 2)).map fun a => (it (2 * a + c)).1 := by
  rw [chainPairs_bulk f c n hc, insertionSort_of_inc]
  · simp [List.map_map, Function.comp_def]
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => le_of_lt h)

/-- **The interior chain as consumed by `runsChain`** (bridge paths and non-reversed `T`-blocks).
With `L = M + 1` items (`M` pairs, interior pairs `0 … M-2`), the chains have lengths
`A_0 = (M-1+1)/2 = M/2`… i.e. `((L-1-c)/2)`, and entries `LB(item 2a+c+1)` = LB of interior pair
`2a + c`. -/
theorem chain_interior (f c L : ℕ) (hc : c ≤ 1) (it : ℕ → Item) :
    ((chainPairs ((List.range L).map fun i =>
        (it i, if 1 ≤ i ∧ i + 2 ≤ L then some (f, (i - 1) % 2, (i - 1) / 2) else none)) (f, c)).insertionSort
      (fun x y => x.1 ≤ y.1)).map Prod.snd =
      (List.range ((L - 1 - c) / 2)).map fun a => (it (2 * a + c + 1)).1 := by
  rw [chainPairs_interior f c L hc, insertionSort_of_inc]
  · simp [List.map_map, Function.comp_def]
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => le_of_lt h)

lemma chainPairs_reverse (ps : List (Item × Option (ℕ × ℕ × ℕ))) (ch : ℕ × ℕ) :
    chainPairs ps.reverse ch = (chainPairs ps ch).reverse := by
  unfold chainPairs
  rw [List.filterMap_reverse, List.filter_reverse, List.map_reverse]

/-- **The reversed bulk chain** (reversed orientation: item `i` carries position data of
`n-1-i`): after sorting it is the forward chain of the reversed items. -/
theorem chain_bulk_rev (f c n : ℕ) (hc : c ≤ 1) (it : ℕ → Item) :
    ((chainPairs ((List.range n).map fun i =>
        (it i, some (f, (n - 1 - i) % 2, (n - 1 - i) / 2))) (f, c)).insertionSort
      (fun x y => x.1 ≤ y.1)).map Prod.snd =
      (List.range ((n + 1 - c) / 2)).map fun a => (it (n - 1 - (2 * a + c))).1 := by
  have hl : ((List.range n).map fun i => (it i, some (f, (n - 1 - i) % 2, (n - 1 - i) / 2))) =
      ((List.range n).map fun j => (it (n - 1 - j), some (f, j % 2, j / 2))).reverse := by
    rw [← List.map_reverse, List.range_eq_range', List.reverse_range', List.map_map, ← List.range_eq_range']
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp_apply]
    rw [show 0 + n - 1 - j = n - 1 - j by omega, show n - 1 - (n - 1 - j) = j by omega]
  rw [hl, chainPairs_reverse, chainPairs_bulk f c n hc (fun j => it (n - 1 - j)), insertionSort_of_dec]
  · simp [List.map_map, Function.comp_def]
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact List.pairwise_lt_range

end Erdos883.Mid
