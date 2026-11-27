import Erdos883.MidBox

/-!
# Mid range: a fast evaluator of the certified slack, proved conservative (F1)

`Box.slackPv` (the specification, transcribed from P1/M1) evaluates, for every item threshold
`v`, `Mass(v)` and `RUNS(v)` by a full pass over the list: `O(L²)` ℚ-operations, too slow for the
kernel at `M = 400` (`L ≈ 800`). `fastSlack` computes the same minimum by one sort of an event
list (items, run starts, run ends) and one sweep: `O(L log L)`.

* `fastSlack_le : fastSlack b uw e ≤ slackPv K0 b uw e` (proved; the sweep may only be smaller,
  at positions inside a group of equal keys).
* `boxCheckG_mono`, `stripPassesG_mono`, `smallkPassesG_mono`: a certificate that passes with a
  pointwise smaller slack function passes with `slackI`.
* `boxCheck_of_fast`, `stripPasses_of_fast`, `smallkPasses_of_fast`: the kernel checks of the
  fast evaluator imply the specification checks of `MidBox.lean`.

The sort is a merge sort with fuel (`msortF`, structural, kernel-reducible); only its
permutation property is proved: sortedness of the output is **checked** at run time (`sortedB`).
-/

namespace Erdos883.Mid

open Erdos883.Asym.Box

/-! ## Merge sort with fuel -/

section SortF
variable {α : Type} (le : α → α → Bool)

def mergeF : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

theorem mergeF_perm : ∀ f (xs ys : List α), (mergeF le f xs ys).Perm (xs ++ ys) := by
  intro f
  induction f with
  | zero => intro xs ys; simp [mergeF]
  | succ f ih =>
    intro xs ys
    match xs, ys with
    | [], ys => simp [mergeF]
    | x :: xs, [] => simp [mergeF]
    | x :: xs, y :: ys =>
      simp only [mergeF]
      split_ifs
      · exact (ih xs (y :: ys)).cons x
      · refine ((ih (x :: xs) ys).cons y).trans ?_
        simp only [List.cons_append]
        refine List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons x ?_)
        exact List.perm_middle.symm

def splitA : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: l => ((splitA l).1.cons a, (splitA l).2.cons b)

theorem splitA_perm : ∀ l : List α, ((splitA l).1 ++ (splitA l).2).Perm l
  | [] => by simp [splitA]
  | [a] => by simp [splitA]
  | a :: b :: l => by
    simp only [splitA, List.cons_append]
    refine List.Perm.cons a ?_
    refine List.perm_middle.trans ?_
    exact (splitA_perm l).cons b

def msortF : ℕ → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | f + 1, a :: b :: l =>
    mergeF le (l.length + 2) (msortF f (splitA (a :: b :: l)).1) (msortF f (splitA (a :: b :: l)).2)

theorem msortF_perm : ∀ f (l : List α), (msortF le f l).Perm l := by
  intro f
  induction f with
  | zero => intro l; simp [msortF]
  | succ f ih =>
    intro l
    match l with
    | [] => simp [msortF]
    | [a] => simp [msortF]
    | a :: b :: l =>
      simp only [msortF]
      refine (mergeF_perm le _ _ _).trans ?_
      exact ((ih _).append (ih _)).trans (splitA_perm _)

end SortF

/-! ## Events and the sweep -/

/-- An event: key, mass increment, unit-demand increment, run increment. -/
structure Ev where
  key : ℚ
  dm : ℚ
  du : ℕ
  dr : ℤ

def sortedB : List Ev → Bool
  | a :: b :: l => decide (a.key ≤ b.key) && sortedB (b :: l)
  | _ => true

/-- Item events. -/
def itemEvs (b : Built) : List Ev := b.items.map fun it => ⟨it.1, it.2.1, it.2.2, 0⟩

/-- The `(family, parity)` chains of `runsAt`, as lists of thresholds in position order
(literally the lists built inside `Box.runsAt`). -/
def chainL (b : Built) (ch : ℕ × ℕ) : List ℚ :=
  let pairs := (b.items.zip b.tags).filterMap fun (it, tg) =>
    match tg with
    | some (f, par, pos) => some ((f, par), pos, it.1)
    | none => none
  (((pairs.filter (fun p => p.1 = ch)).map (fun p => (p.2.1, p.2.2))).insertionSort
      (fun x y => x.1 ≤ y.1)).map Prod.snd

/-- Run events of one chain: a run starts at `x_i` if `i = 0` or `x_i < x_{i-1}`, and (for
`i > 0`) the run counted by `x_i` stops at `x_{i-1}`. -/
def runEvs : List ℚ → Option ℚ → List Ev
  | [], _ => []
  | x :: r, none => ⟨x, 0, 0, 1⟩ :: runEvs r (some x)
  | x :: r, some p =>
    (if x < p then [⟨x, 0, 0, 1⟩, ⟨p, 0, 0, -1⟩] else []) ++ runEvs r (some x)

def chains : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 0), (1, 1)]

def allEvs (b : Built) : List Ev :=
  itemEvs b ++ chains.flatMap fun ch => runEvs (chainL b ch) none

/-- Sweep: accumulated `(mass, units, runs)`, running minimum of
`key - mass - units·uw - (runs + C0)·uw`. -/
def sweep (uw C0 : ℚ) : List Ev → ℚ → ℕ → ℤ → ℚ → ℚ
  | [], _, _, _, mn => mn
  | e :: r, m, u, rr, mn =>
    sweep uw C0 r (m + e.dm) (u + e.du) (rr + e.dr)
      (min mn (e.key - (m + e.dm) - ((u + e.du : ℕ) : ℚ) * uw - (((rr + e.dr : ℤ) : ℚ) + C0) * uw))

/-- The minimum of `slackPv` (specification, `O(L²)`). -/
def specMin (b : Built) (uw C0 : ℚ) : ℚ :=
  let vals := b.items.map fun it =>
    let mb := massBelow b it.1
    it.1 - mb.1 - (mb.2 : ℚ) * uw - ((runsAt b it.1 : ℚ) + C0) * uw
  vals.foldl min (vals.headD 0)

/-- The fast minimum (falls back to `specMin` if the sort check fails, which does not happen). -/
def fastMin (b : Built) (uw C0 : ℚ) : ℚ :=
  match b.items with
  | [] => 0
  | it :: _ =>
    let s := msortF (fun x y : Ev => decide (x.key ≤ y.key)) (allEvs b).length (allEvs b)
    if sortedB s then sweep uw C0 s 0 0 0 it.1 else specMin b uw C0

/-- Fast certified slack (`K0` constants: `C0 = 6`, `RES = 16`, `τ = 0`). -/
def fastSlack (b : Built) (uw e : ℚ) : ℚ := fastMin b uw 6 - b.D - (e + 16) * uw - 0

def fastSlackI (I : Iv) (b : Built) : ℚ := fastSlack b I.u1 I.e

/-! ## Correctness of the sweep -/

theorem sweep_le_mn (uw C0 : ℚ) : ∀ (l : List Ev) m u rr mn, sweep uw C0 l m u rr mn ≤ mn := by
  intro l
  induction l with
  | nil => intro m u rr mn; simp [sweep]
  | cons e r ih =>
    intro m u rr mn
    simp only [sweep]
    exact (ih _ _ _ _).trans (min_le_left _ _)

def sumDm (l : List Ev) : ℚ := (l.map Ev.dm).sum
def sumDu (l : List Ev) : ℕ := (l.map Ev.du).sum
def sumDr (l : List Ev) : ℤ := (l.map Ev.dr).sum

theorem sweep_prefix (uw C0 v : ℚ) : ∀ (p s : List Ev) m u rr mn, p ≠ [] → (∀ e ∈ p, e.key ≤ v) →
    sweep uw C0 (p ++ s) m u rr mn ≤
      v - (m + sumDm p) - ((u + sumDu p : ℕ) : ℚ) * uw - (((rr + sumDr p : ℤ) : ℚ) + C0) * uw := by
  intro p
  induction p with
  | nil => intro s m u rr mn h; exact absurd rfl h
  | cons e p ih =>
    intro s m u rr mn _ hk
    simp only [List.cons_append, sweep]
    by_cases hp : p = []
    · subst hp
      simp only [List.nil_append, sumDm, sumDu, sumDr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      refine (sweep_le_mn uw C0 _ _ _ _ _).trans ((min_le_right _ _).trans ?_)
      have := hk e (by simp)
      linarith
    · refine (ih s (m + e.dm) (u + e.du) (rr + e.dr) _ hp
        (fun x hx => hk x (by simp [hx]))).trans (le_of_eq ?_)
      simp only [sumDm, sumDu, sumDr, List.map_cons, List.sum_cons]
      push_cast
      ring

theorem sortedB_head {a : Ev} : ∀ {r : List Ev}, sortedB (a :: r) = true → ∀ e ∈ r, a.key ≤ e.key
  | [], _, e, he => by simp at he
  | b :: r, h, e, he => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact h.1.trans (sortedB_head h.2 e he)

theorem sortedB_tail {a : Ev} {r : List Ev} (h : sortedB (a :: r) = true) : sortedB r = true := by
  match r, h with
  | [], _ => rfl
  | b :: r, h =>
    simp only [sortedB, Bool.and_eq_true] at h
    exact h.2

theorem takeWhile_eq_filter (v : ℚ) : ∀ s : List Ev, sortedB s = true →
    s.takeWhile (fun e => decide (e.key ≤ v)) = s.filter (fun e => decide (e.key ≤ v)) := by
  intro s
  induction s with
  | nil => intro _; rfl
  | cons a r ih =>
    intro h
    by_cases ha : a.key ≤ v
    · rw [List.takeWhile_cons_of_pos (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        ih (sortedB_tail h)]
    · rw [List.takeWhile_cons_of_neg (by simpa using ha), List.filter_cons_of_neg (by simpa using ha)]
      symm
      rw [List.filter_eq_nil_iff]
      intro e he
      have := sortedB_head h e he
      simp only [decide_eq_true_eq]
      intro hle; exact ha (this.trans hle)

/-! ## Sums over the events -/

lemma sum_filter_append (f : Ev → ℚ) (p : Ev → Bool) (l₁ l₂ : List Ev) :
    (((l₁ ++ l₂).filter p).map f).sum = ((l₁.filter p).map f).sum + ((l₂.filter p).map f).sum := by
  simp [List.filter_append]

/-- `massBelow` as a fold with an arbitrary start. -/
lemma massBelow_foldl (v : ℚ) : ∀ (l : List Item) (acc : ℚ × ℕ),
    l.foldl (fun acc it => if it.1 ≤ v then (acc.1 + it.2.1, acc.2 + it.2.2) else acc) acc =
      (acc.1 + ((l.filter (fun it => decide (it.1 ≤ v))).map (fun it => it.2.1)).sum,
       acc.2 + ((l.filter (fun it => decide (it.1 ≤ v))).map (fun it => it.2.2)).sum) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons it l ih =>
    intro acc
    simp only [List.foldl_cons]
    by_cases h : it.1 ≤ v
    · rw [if_pos h, ih, List.filter_cons_of_pos (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
      constructor <;> ring
    · rw [if_neg h, ih, List.filter_cons_of_neg (by simpa using h)]

lemma itemEvs_dm (b : Built) (v : ℚ) :
    sumDm ((itemEvs b).filter (fun e => decide (e.key ≤ v))) = (massBelow b v).1 := by
  unfold massBelow sumDm itemEvs
  rw [massBelow_foldl, List.filter_map, List.map_map]
  simp only [zero_add]
  rfl

lemma itemEvs_du (b : Built) (v : ℚ) :
    sumDu ((itemEvs b).filter (fun e => decide (e.key ≤ v))) = (massBelow b v).2 := by
  unfold massBelow sumDu itemEvs
  rw [massBelow_foldl, List.filter_map, List.map_map]
  simp only [zero_add]
  rfl

lemma itemEvs_dr (b : Built) (v : ℚ) :
    sumDr ((itemEvs b).filter (fun e => decide (e.key ≤ v))) = 0 := by
  unfold sumDr itemEvs
  rw [List.filter_map, List.map_map]
  simp [Function.comp_def]

lemma runEvs_dm (v : ℚ) : ∀ (l : List ℚ) (pr : Option ℚ),
    sumDm ((runEvs l pr).filter (fun e => decide (e.key ≤ v))) = 0 ∧
    sumDu ((runEvs l pr).filter (fun e => decide (e.key ≤ v))) = 0 := by
  intro l
  induction l with
  | nil => intro pr; simp [runEvs, sumDm, sumDu]
  | cons x r ih =>
    intro pr
    cases pr with
    | none =>
      have := ih (some x)
      simp only [sumDm, sumDu] at this ⊢
      simp only [runEvs, List.filter_cons]
      split_ifs <;> simp [this.1, this.2]
    | some p =>
      have := ih (some x)
      simp only [sumDm, sumDu] at this ⊢
      simp only [runEvs, List.filter_append, List.map_append, List.sum_append, this.1, this.2,
        add_zero]
      split_ifs <;> simp [List.filter_cons] <;> split_ifs <;> simp

/-- **Run identity**: `runsChain v l prev` equals the sum of the run increments of the events with
key `≤ v`. -/
lemma runEvs_dr (v : ℚ) : ∀ (l : List ℚ) (pr : Option ℚ),
    ((runsChain v l pr : ℕ) : ℤ) = sumDr ((runEvs l pr).filter (fun e => decide (e.key ≤ v))) := by
  intro l
  induction l with
  | nil => intro pr; simp [runEvs, runsChain, sumDr]
  | cons x r ih =>
    intro pr
    cases pr with
    | none =>
      simp only [runsChain, runEvs, List.filter_cons]
      have := ih (some x)
      simp only [sumDr] at this ⊢
      by_cases hx : x ≤ v
      · simp [hx, this]
      · simp [hx, this]
    | some p =>
      simp only [runsChain, runEvs, List.filter_append]
      have := ih (some x)
      simp only [sumDr, List.map_append, List.sum_append] at this ⊢
      push_cast
      rw [this]
      by_cases hxp : x < p
      · simp only [hxp, if_true]
        by_cases hx : x ≤ v <;> by_cases hp : p ≤ v
        · simp [hx, hp]
        · simp [hx, hp]
        · exfalso; exact hx (le_of_lt (lt_of_lt_of_le hxp hp))
        · simp [List.filter_cons, hx, hp]
      · simp only [hxp, if_false, List.filter_nil, List.map_nil, List.sum_nil, zero_add]
        by_cases hx : x ≤ v
        · simp only [hx, decide_true, Bool.true_and, add_left_inj]
          have : ¬ v < p := fun h => hxp (lt_of_le_of_lt hx h)
          simp [this]
        · simp [hx]

lemma runsAt_eq (b : Built) (v : ℚ) :
    runsAt b v = chains.foldl (fun acc ch => acc + runsChain v (chainL b ch) none) 0 := rfl

lemma foldl_add_ch (b : Built) (v : ℚ) : ∀ (l : List (ℕ × ℕ)) (a : ℕ),
    ((l.foldl (fun acc ch => acc + runsChain v (chainL b ch) none) a : ℕ) : ℤ) =
      (a : ℤ) + sumDr ((l.flatMap fun ch => runEvs (chainL b ch) none).filter
        (fun e => decide (e.key ≤ v))) := by
  intro l
  induction l with
  | nil => intro a; simp [sumDr]
  | cons ch l ih =>
    intro a
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih]
    have h1 := runEvs_dr v (chainL b ch) none
    simp only [sumDr, List.filter_append, List.map_append, List.sum_append] at h1 ⊢
    push_cast
    rw [h1]; ring

lemma flat_dm (b : Built) (v : ℚ) : ∀ (l : List (ℕ × ℕ)),
    sumDm ((l.flatMap fun ch => runEvs (chainL b ch) none).filter (fun e => decide (e.key ≤ v))) = 0 ∧
    sumDu ((l.flatMap fun ch => runEvs (chainL b ch) none).filter (fun e => decide (e.key ≤ v))) = 0 := by
  intro l
  induction l with
  | nil => simp [sumDm, sumDu]
  | cons ch l ih =>
    simp only [List.flatMap_cons]
    have h := runEvs_dm v (chainL b ch) none
    simp only [sumDm, sumDu, List.filter_append, List.map_append, List.sum_append] at h ih ⊢
    rw [h.1, h.2, ih.1, ih.2]; simp

/-! ## The main inequality -/

theorem perm_sum_filter {l₁ l₂ : List Ev} (h : l₁.Perm l₂) (p : Ev → Bool) :
    sumDm (l₁.filter p) = sumDm (l₂.filter p) ∧ sumDu (l₁.filter p) = sumDu (l₂.filter p) ∧
      sumDr (l₁.filter p) = sumDr (l₂.filter p) := by
  have hp := h.filter p
  exact ⟨(hp.map _).sum_eq, (hp.map _).sum_eq, (hp.map _).sum_eq⟩

lemma foldl_min_ge {c : ℚ} : ∀ (l : List ℚ) (a : ℚ), c ≤ a → (∀ x ∈ l, c ≤ x) → c ≤ l.foldl min a := by
  intro l
  induction l with
  | nil => intro a ha _; simpa using ha
  | cons x l ih =>
    intro a ha hl
    simp only [List.foldl_cons]
    exact ih _ (le_min ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))

theorem key_le (b : Built) (uw : ℚ) (s : List Ev) (hs : sortedB s = true)
    (hp : s.Perm (allEvs b)) (mn : ℚ) (it : Item) (hit : it ∈ b.items) :
    sweep uw 6 s 0 0 0 mn ≤ it.1 - (massBelow b it.1).1 - ((massBelow b it.1).2 : ℚ) * uw -
      ((runsAt b it.1 : ℚ) + 6) * uw := by
  have hsplit := (List.takeWhile_append_dropWhile (p := fun e : Ev => decide (e.key ≤ it.1))
    (l := s)).symm
  have htw := takeWhile_eq_filter it.1 s hs
  have hmem : (⟨it.1, it.2.1, it.2.2, 0⟩ : Ev) ∈ s := by
    refine hp.symm.subset ?_
    unfold allEvs itemEvs
    exact List.mem_append_left _ (List.mem_map.2 ⟨it, hit, rfl⟩)
  have hne : s.takeWhile (fun e : Ev => decide (e.key ≤ it.1)) ≠ [] := by
    rw [htw]
    intro h
    have : (⟨it.1, it.2.1, it.2.2, 0⟩ : Ev) ∈ s.filter (fun e : Ev => decide (e.key ≤ it.1)) :=
      List.mem_filter.2 ⟨hmem, by simp⟩
    rw [h] at this; simp at this
  have hkey : ∀ e ∈ s.takeWhile (fun e : Ev => decide (e.key ≤ it.1)), e.key ≤ it.1 := by
    intro e he
    rw [htw] at he
    simpa using (List.mem_filter.1 he).2
  have h1 := sweep_prefix uw 6 it.1 _ (s.dropWhile (fun e : Ev => decide (e.key ≤ it.1))) 0 0 0 mn
    hne hkey
  rw [← hsplit] at h1
  refine h1.trans (le_of_eq ?_)
  rw [htw]
  obtain ⟨e1, e2, e3⟩ := perm_sum_filter hp (fun e : Ev => decide (e.key ≤ it.1))
  rw [e1, e2, e3]
  unfold allEvs
  have hf := flat_dm b it.1 chains
  have hr := foldl_add_ch b it.1 chains 0
  have hi1 := itemEvs_dm b it.1
  have hi2 := itemEvs_du b it.1
  have hi3 := itemEvs_dr b it.1
  rw [← runsAt_eq] at hr
  simp only [sumDm, sumDu, sumDr, List.filter_append, List.map_append, List.sum_append] at hf hr hi1 hi2 hi3 ⊢
  rw [hf.1, hf.2, hi1, hi2, hi3, Nat.cast_zero, zero_add] at *
  rw [← hr]
  push_cast
  ring

theorem fastMin_le (b : Built) (uw : ℚ) : fastMin b uw 6 ≤ specMin b uw 6 := by
  unfold fastMin
  split
  · rename_i h; simp [specMin, h]
  · rename_i it0 rest h
    simp only []
    split_ifs with hs
    · have hp := msortF_perm (fun x y : Ev => decide (x.key ≤ y.key)) (allEvs b).length (allEvs b)
      unfold specMin
      simp only []
      rw [h]
      simp only [List.map_cons, List.headD_cons, List.foldl_cons, min_self]
      apply foldl_min_ge
      · exact key_le b uw _ hs hp _ it0 (by rw [h]; simp)
      · intro x hx
        obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
        exact key_le b uw _ hs hp _ it (by rw [h]; simp [hit])
    · exact le_rfl

theorem slackPv_K0 (b : Built) (uw e : ℚ) :
    slackPv K0 b uw e = specMin b uw 6 - b.D - (e + 16) * uw - 0 := rfl

/-- **The fast slack is conservative.** -/
theorem fastSlack_le (b : Built) (uw e : ℚ) : fastSlack b uw e ≤ slackPv K0 b uw e := by
  rw [slackPv_K0]; unfold fastSlack
  linarith [fastMin_le b uw]

theorem fastSlackI_le (I : Iv) (b : Built) : fastSlackI I b ≤ slackI I b := fastSlack_le _ _ _

/-! ## Monotonicity of the checks in the slack function -/

theorem boxCheckG_mono {sl₁ sl₂ : Built → ℚ} (h : ∀ b, sl₁ b ≤ sl₂ b) {I : Iv} {mdl : Model}
    {ia ib ic M : ℕ} {opt : Kind × ℕ × Bool} (hc : boxCheckG sl₁ I mdl ia ib ic M opt = true) :
    boxCheckG sl₂ I mdl ia ib ic M opt = true := by
  unfold boxCheckG at hc ⊢
  split at hc
  · exact absurd hc (by simp)
  · rename_i b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    exact ⟨hc.1.trans (h b), hc.2⟩

theorem boxCheck_of_fast {I : Iv} {mdl : Model} {ia ib ic M : ℕ} {opt : Kind × ℕ × Bool}
    (hc : boxCheckG (fastSlackI I) I mdl ia ib ic M opt = true) :
    boxCheck I mdl ia ib ic M opt = true :=
  boxCheckG_mono (fastSlackI_le I) hc

/-- Pointwise order of optional values (both absent, or both present and `≤`). -/
def OptLe : Option ℚ → Option ℚ → Prop
  | none, none => True
  | some x, some y => x ≤ y
  | _, _ => False

theorem optMax_mono_aux : ∀ (l₁ l₂ : List (Option ℚ)), List.Forall₂ OptLe l₁ l₂ →
    ∀ a₁ a₂, OptLe a₁ a₂ →
    OptLe (l₁.foldl (fun acc o => match acc, o with
      | none, o => o
      | some a, none => some a
      | some a, some b => some (max a b)) a₁)
      (l₂.foldl (fun acc o => match acc, o with
      | none, o => o
      | some a, none => some a
      | some a, some b => some (max a b)) a₂) := by
  intro l₁ l₂ h
  induction h with
  | nil => intro a₁ a₂ ha; exact ha
  | @cons o₁ o₂ r₁ r₂ hab _ ih =>
    intro a₁ a₂ ha
    simp only [List.foldl_cons]
    apply ih
    match a₁, a₂, o₁, o₂, ha, hab with
    | none, none, none, none, _, _ => trivial
    | none, none, some x, some y, _, h => exact h
    | some a, some b, none, none, h, _ => exact h
    | some a, some b, some x, some y, h1, h2 => exact max_le_max h1 h2

theorem optMax_mono {l₁ l₂ : List (Option ℚ)} (h : List.Forall₂ OptLe l₁ l₂) :
    OptLe (optMax l₁) (optMax l₂) := optMax_mono_aux l₁ l₂ h none none trivial

theorem okG_mono {o₁ o₂ : Option ℚ} (h : OptLe o₁ o₂) (h1 : okG o₁ = true) : okG o₂ = true := by
  match o₁, o₂, h with
  | some x, some y, h =>
    simp only [okG, decide_eq_true_eq] at h1 ⊢; exact h1.trans h
  | none, none, _ => exact h1

theorem gList_mono {sl₁ sl₂ : Built → ℚ} (h : ∀ b, sl₁ b ≤ sl₂ b) (p : Option ℚ) (os : List Bool)
    (mk : ℚ → Bool → Built) : List.Forall₂ OptLe (gList sl₁ p os mk) (gList sl₂ p os mk) := by
  cases p with
  | none => exact List.Forall₂.nil
  | some q =>
    simp only [gList]
    induction os with
    | nil => exact List.Forall₂.nil
    | cons o os ih => exact List.Forall₂.cons (h _) ih

theorem forall₂_append {a₁ a₂ b₁ b₂ : List (Option ℚ)} (ha : List.Forall₂ OptLe a₁ a₂)
    (hb : List.Forall₂ OptLe b₁ b₂) : List.Forall₂ OptLe (a₁ ++ b₁) (a₂ ++ b₂) := by
  induction ha with
  | nil => simpa using hb
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem stripSubG_mono {sl₁ sl₂ : Built → ℚ} (h : ∀ b, sl₁ b ≤ sl₂ b) {I : Iv} {mdl : Model}
    {Mb Mt : ℕ} {kl kh rl rh mulo : ℚ} (hc : stripSubG sl₁ I mdl Mb Mt kl kh rl rh mulo = true) :
    stripSubG sl₂ I mdl Mb Mt kl kh rl rh mulo = true := by
  unfold stripSubG at hc ⊢
  simp only [] at hc ⊢
  split at hc
  · rename_i cb ct _ _
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
    refine ⟨okG_mono (optMax_mono (forall₂_append (gList_mono h _ _ _) (gList_mono h _ _ _))) hc.1, ?_⟩
    rcases hc.2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (okG_mono (optMax_mono (forall₂_append (gList_mono h _ _ _)
        (gList_mono h _ _ _))) h2)
  · exact absurd hc (by simp)

theorem stripPasses_of_fast {I : Iv} {mdl : Model} {ia : ℕ}
    (hc : StripPassesG (fastSlackI I) I mdl ia) : StripPasses I mdl ia := by
  intro sb hsb
  obtain ⟨Mb, Mt, hM⟩ := hc sb hsb
  exact ⟨Mb, Mt, stripSubG_mono (fastSlackI_le I) hM⟩

theorem smallkSubG_mono {sl₁ sl₂ : Built → ℚ} (h : ∀ b, sl₁ b ≤ sl₂ b) {I : Iv} {mdl : Model}
    {M : ℕ} {rl rh : ℚ} (hc : smallkSubG sl₁ I mdl M rl rh = true) :
    smallkSubG sl₂ I mdl M rl rh = true := by
  unfold smallkSubG at hc ⊢
  simp only [] at hc ⊢
  split at hc
  · exact absurd hc (by simp)
  · rename_i c _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    refine ⟨⟨?_, hc.1.2⟩, hc.2⟩
    linarith [hc.1.1, h (buildTOnly c (rl - rh - 4 * I.u1, 1 - rh - 4 * I.u1) (H - rl))]

theorem smallkPasses_of_fast {I : Iv} {mdl : Model} (hc : SmallkPassesG (fastSlackI I) I mdl) :
    SmallkPasses I mdl := fun i hi => by
  obtain ⟨M, hM⟩ := hc i hi
  exact ⟨M, smallkSubG_mono (fastSlackI_le I) hM⟩

end Erdos883.Mid
