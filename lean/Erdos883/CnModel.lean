import Erdos883.CnBasic

/-!
# C(n), agent L6: the model lists and the generic demand bound

Big vertices of a cycle shape are described in the model by *descriptors* `(isT, a)`: a `T`-vertex
lying in `tL.drop a`, or a unit lying in `uL.drop a` (rank at least `a` in the rank lists
`uL`, `tL`). Pool bounds are separable: `#{x ∈ C : (x,u)=(x,v)=1} ≥ |C| - hc C u - hc C v`, and
`hc C x ≤ tab a` whenever `x ∈ list.drop a` (`TabsOK`).
-/

namespace Erdos883
namespace Cn

open Finset Assembly

/-- The five suffix-maximum tables (functions of a rank). -/
structure Tabs where
  ev : ℕ → ℕ
  tt : ℕ → ℕ
  eu : ℕ → ℕ
  nu : ℕ → ℕ
  et : ℕ → ℕ

/-- Number of other units non-coprime to `u`. -/
def ncU (n u : ℕ) : ℕ := hc ((uns n).erase u) u

/-- Rank lists: `uL` lists exactly the units of `[1,n]`, `tL` exactly the `T`-elements. -/
def Valid (n : ℕ) (uL tL : List ℕ) : Prop :=
  uL.Nodup ∧ tL.Nodup ∧ (∀ x, x ∈ uL ↔ x ∈ uns n) ∧ (∀ x, x ∈ tL ↔ x ∈ tts n)

def TabsOK (n : ℕ) (uL tL : List ℕ) (tb : Tabs) : Prop :=
  (∀ a x, x ∈ uL.drop a → hc (evs n) x ≤ tb.ev a ∧ hc (tts n) x ≤ tb.tt a ∧
      hc (ens n) x ≤ tb.eu a ∧ ncU n x ≤ tb.nu a) ∧
    (∀ a x, x ∈ tL.drop a → hc (ens n) x ≤ tb.et a)

/-- Descriptor relation. -/
def RelD (uL tL : List ℕ) (x : ℕ) (p : Bool × ℕ) : Prop :=
  if p.1 then x ∈ tL.drop p.2 else x ∈ uL.drop p.2

def hEof (tb : Tabs) (p : Bool × ℕ) : ℕ := if p.1 then tb.et p.2 else tb.eu p.2

/-- Model lower bound for demand `d`, with socket descriptors `bm d`, `bm (d+1)`. -/
def modelF (n : ℕ) (tb : Tabs) (D1 pen tE : ℕ) (bm : ℕ → Bool × ℕ) (d : ℕ) : ℕ :=
  if d < tE then (n / 2 - n / 6) - D1 - hEof tb (bm d) - hEof tb (bm (d + 1))
  else if (bm d).1 = false ∧ (bm (d + 1)).1 = false then
    (n / 2 - D1 - tb.ev (bm d).2 - tb.ev (bm (d + 1)).2) +
      ((n + 3) / 6 - pen - tb.tt (bm d).2 - tb.tt (bm (d + 1)).2)
  else 0

theorem hE_le {n : ℕ} {uL tL : List ℕ} {tb : Tabs} (htb : TabsOK n uL tL tb) {x : ℕ}
    {p : Bool × ℕ} (h : RelD uL tL x p) : hc (ens n) x ≤ hEof tb p := by
  unfold RelD at h; unfold hEof
  split_ifs at h ⊢
  · exact htb.2 _ _ h
  · exact (htb.1 _ _ h).2.2.1

theorem IsE_of_ens {n x : ℕ} (h : x ∈ ens n) : IsE x := by
  simp only [ens, mem_filter] at h; exact h.2

/-- **Generic demand bound.** -/
theorem modelF_le {n : ℕ} {uL tL : List ℕ} {tb : Tabs} (htb : TabsOK n uL tL tb)
    {A : Finset ℕ} (b : ℕ → ℕ) (bm : ℕ → Bool × ℕ) (tE : ℕ) (blk : Finset ℕ) {D1 pen : ℕ}
    (hD : Dd n A ≤ D1) (hpen : Rr n A + blk.card ≤ pen) (d : ℕ)
    (h0 : RelD uL tL (b d) (bm d)) (h1 : RelD uL tL (b (d + 1)) (bm (d + 1))) :
    modelF n tb D1 pen tE bm d ≤ (demand A b tE blk d).card := by
  unfold modelF demand PosClass
  by_cases hd : d < tE
  · rw [ite_eq_left hd]
    simp only [ite_eq_left hd]
    have hsub : ((ens n).filter fun x => x ∈ A ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)))
        ⊆ A.filter fun x => IsE x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.2.1, IsE_of_ens hx.1, hx.2.2⟩
    have hp := pool A (ens n) (b d) (b (d + 1))
    have hc1 := card_le_card hsub
    have hs : (ens n \ A).card ≤ Dd n A := card_le_card (sdiff_subset_sdiff (ens_subset_evs n) le_rfl)
    have e1 := hE_le htb h0
    have e2 := hE_le htb h1
    rw [card_ens] at hp
    omega
  · rw [ite_eq_right hd]
    simp only [ite_eq_right hd]
    split_ifs with hU
    · obtain ⟨hU0, hU1⟩ := hU
      have r0 : b d ∈ uL.drop (bm d).2 := by unfold RelD at h0; rw [ite_eq_right (by simp [hU0])] at h0; exact h0
      have r1 : b (d + 1) ∈ uL.drop (bm (d + 1)).2 := by
        unfold RelD at h1; rw [ite_eq_right (by simp [hU1])] at h1; exact h1
      obtain ⟨a1, a2, -, -⟩ := htb.1 _ _ r0
      obtain ⟨a3, a4, -, -⟩ := htb.1 _ _ r1
      have p1 := pool A (evs n) (b d) (b (d + 1))
      have p2 := pool A (tts n \ blk) (b d) (b (d + 1))
      set F1 := (evs n).filter fun x => x ∈ A ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1))
      set F2 := (tts n \ blk).filter fun x => x ∈ A ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1))
      have hsub : F1 ∪ F2 ⊆ A.filter fun x => IsLink blk x ∧ Nat.Coprime (b d) x ∧
          Nat.Coprime x (b (d + 1)) := by
        intro x hx
        simp only [F1, F2, mem_union, mem_filter, mem_sdiff, evs, tts] at hx ⊢
        rcases hx with ⟨⟨-, h2⟩, hA, hc⟩ | ⟨⟨⟨-, h2⟩, hb⟩, hA, hc⟩
        · exact ⟨hA, Or.inl h2, hc⟩
        · exact ⟨hA, Or.inr ⟨h2, hb⟩, hc⟩
      have hdisj : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [F1, F2, mem_filter, mem_sdiff, evs, tts] at h1 h2
        omega
      have hc1 := card_le_card hsub
      rw [card_union_of_disjoint hdisj] at hc1
      have q1 : (tts n).card - blk.card ≤ (tts n \ blk).card := le_card_sdiff blk (tts n)
      have q2 : ((tts n \ blk) \ A).card ≤ Rr n A :=
        card_le_card (sdiff_subset_sdiff sdiff_subset le_rfl)
      have q3 := hc_mono (sdiff_subset (s := tts n) (t := blk)) (b d)
      have q4 := hc_mono (sdiff_subset (s := tts n) (t := blk)) (b (d + 1))
      rw [card_evs] at p1
      rw [card_tts] at q1
      unfold Dd at hD
      omega
    · exact Nat.zero_le _

/-! ## Good lists -/

/-- Computable goodness test of a list (naive quadratic version). -/
def goodB (l : List ℕ) : Bool :=
  (List.range l.length).all fun v => decide ((l.filter fun x => decide (x ≤ v)).length ≤ v)

theorem card_filter_range_eq (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range m).filter p).card = ((List.range m).filter fun x => decide (p x)).length := rfl

theorem goodList_of_goodB {m : ℕ} {lam : ℕ → ℕ} (h : goodB ((List.range m).map lam) = true) :
    GoodList m lam := by
  intro v
  rw [card_filter_range_eq]
  have hlen : ((List.range m).filter fun x => decide (lam x ≤ v)).length =
      (((List.range m).map lam).filter fun x => decide (x ≤ v)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hlen]
  by_cases hv : v < m
  · unfold goodB at h
    rw [List.all_eq_true] at h
    have := h v (by simp [hv])
    simpa using this
  · calc _ ≤ ((List.range m).map lam).length := List.length_filter_le _ _
      _ = m := by simp
      _ ≤ v := by omega

/-! ## Faster goodness test: merge sort (only the permutation property matters) -/

def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l1, l2 => l1 ++ l2
  | _ + 1, [], l2 => l2
  | _ + 1, a :: l1, [] => a :: l1
  | f + 1, a :: l1, b :: l2 =>
    if a ≤ b then a :: mergeF f l1 (b :: l2) else b :: mergeF f (a :: l1) l2

theorem mergeF_perm : ∀ (f : ℕ) (l1 l2 : List ℕ), (mergeF f l1 l2).Perm (l1 ++ l2) := by
  intro f
  induction f with
  | zero => intro l1 l2; simp [mergeF]
  | succ f ih =>
    intro l1 l2
    cases l1 with
    | nil => simp [mergeF]
    | cons a l1 =>
      cases l2 with
      | nil => simp [mergeF]
      | cons b l2 =>
        simp only [mergeF]
        split_ifs
        · exact (ih l1 (b :: l2)).cons a
        · refine ((ih (a :: l1) l2).cons b).trans ?_
          exact List.perm_middle.symm

def splitAlt : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: r =>
    match splitAlt r with
    | (x, y) => (a :: x, b :: y)

theorem splitAlt_perm : ∀ l : List ℕ, ((splitAlt l).1 ++ (splitAlt l).2).Perm l
  | [] => by simp [splitAlt]
  | [a] => by simp [splitAlt]
  | a :: b :: r => by
    have ih := splitAlt_perm r
    simp only [splitAlt]
    refine List.Perm.cons a ?_
    refine List.perm_middle.trans ?_
    exact ih.cons b

def msortF : ℕ → List ℕ → List ℕ
  | 0, l => l
  | f + 1, l =>
    match l with
    | [] => []
    | [a] => [a]
    | a :: b :: r =>
      match splitAlt (a :: b :: r) with
      | (x, y) => mergeF 100000 (msortF f x) (msortF f y)

theorem msortF_perm : ∀ (f : ℕ) (l : List ℕ), (msortF f l).Perm l := by
  intro f
  induction f with
  | zero => intro l; simp [msortF]
  | succ f ih =>
    intro l
    match l with
    | [] => simp [msortF]
    | [a] => simp [msortF]
    | a :: b :: r =>
      simp only [msortF]
      have hs := splitAlt_perm (a :: b :: r)
      exact (mergeF_perm _ _ _).trans (((ih _).append (ih _)).trans hs)

def checkIdx : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: r, i => decide (i ≤ x) && checkIdx r (i + 1)

theorem checkIdx_count : ∀ (s : List ℕ) (i : ℕ), checkIdx s i = true →
    ∀ v, (s.filter fun x => decide (x ≤ v)).length ≤ v + 1 - i
  | [], _, _, v => by simp
  | x :: r, i, h, v => by
    simp only [checkIdx, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := checkIdx_count r (i + 1) h.2 v
    rw [List.filter_cons]
    split_ifs with hx
    · simp at hx ⊢; omega
    · omega

/-- Goodness test in `O(m log m)`. -/
def goodB2 (l : List ℕ) : Bool := checkIdx (msortF 40 l) 1

theorem goodList_of_goodB2 {m : ℕ} {lam : ℕ → ℕ} (h : goodB2 ((List.range m).map lam) = true) :
    GoodList m lam := by
  intro v
  rw [card_filter_range_eq]
  have hlen : ((List.range m).filter fun x => decide (lam x ≤ v)).length =
      (((List.range m).map lam).filter fun x => decide (x ≤ v)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hlen, ← ((msortF_perm 40 _).filter _).length_eq]
  have := checkIdx_count _ 1 h v
  omega

/-! ## Goodness test by big-number histogram (each entry is consumed once) -/

/-- `Σ_{x ∈ l, min x m ≥ k} b ^ (min x m - k)`: the histogram of `min x m`, shifted by `k`. -/
def hsum (b m k : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun x => if k ≤ min x m then b ^ (min x m - k) else 0).sum

def hsum0 (b m : ℕ) (l : List ℕ) : ℕ := (l.map fun x => b ^ (min x m)).sum

theorem hsum0_eq (b m : ℕ) (l : List ℕ) : hsum0 b m l = hsum b m 0 l := by
  unfold hsum0 hsum; simp

theorem hterm_split (b m k x : ℕ) :
    (if k ≤ min x m then b ^ (min x m - k) else 0) =
      (if min x m = k then 1 else 0) + b * (if k + 1 ≤ min x m then b ^ (min x m - (k + 1)) else 0) := by
  by_cases c2 : min x m = k
  · rw [if_pos (by omega), if_pos c2, if_neg (by omega), c2, Nat.sub_self, pow_zero, Nat.mul_zero]; rfl
  · by_cases c3 : k + 1 ≤ min x m
    · rw [if_pos (by omega), if_neg c2, if_pos c3,
        show min x m - k = min x m - (k + 1) + 1 by omega, pow_succ']
      omega
    · rw [if_neg (by omega), if_neg c2, if_neg c3, Nat.mul_zero]

theorem hsum_split (b m k : ℕ) : ∀ l : List ℕ,
    hsum b m k l = (l.filter fun x => decide (min x m = k)).length + b * hsum b m (k + 1) l
  | [] => by simp [hsum]
  | x :: l => by
    have ih := hsum_split b m k l
    unfold hsum at ih ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, hterm_split b m k x,
      Nat.mul_add]
    by_cases c : min x m = k
    · rw [List.filter_cons_of_pos (by simpa using c), List.length_cons, if_pos c]; omega
    · rw [List.filter_cons_of_neg (by simpa using c), if_neg c]; omega

theorem length_filter_lt_succ (m k : ℕ) : ∀ l : List ℕ,
    (l.filter fun x => decide (min x m < k + 1)).length =
      (l.filter fun x => decide (min x m < k)).length +
        (l.filter fun x => decide (min x m = k)).length
  | [] => by simp
  | x :: l => by
    have ih := length_filter_lt_succ m k l
    by_cases h1 : min x m < k
    · rw [List.filter_cons_of_pos (by simpa using (show min x m < k + 1 by omega)),
        List.filter_cons_of_pos (by simpa using h1),
        List.filter_cons_of_neg (by simpa using (show ¬ min x m = k by omega))]
      simp only [List.length_cons]; omega
    · by_cases h2 : min x m = k
      · rw [List.filter_cons_of_pos (by simpa using (show min x m < k + 1 by omega)),
          List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_pos (by simpa using h2)]
        simp only [List.length_cons]; omega
      · rw [List.filter_cons_of_neg (by simpa using (show ¬ min x m < k + 1 by omega)),
          List.filter_cons_of_neg (by simpa using h1),
          List.filter_cons_of_neg (by simpa using h2)]
        omega

def goV (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, k, acc, H => decide (acc + H % b ≤ k) && goV b f (k + 1) (acc + H % b) (H / b)

theorem goV_sound (b m : ℕ) (l : List ℕ) (hb : l.length < b) : ∀ (f k acc : ℕ),
    acc = (l.filter fun x => decide (min x m < k)).length →
    goV b f k acc (hsum b m k l) = true →
    ∀ v, k ≤ v → v < k + f → (l.filter fun x => decide (min x m < v + 1)).length ≤ v := by
  intro f
  induction f with
  | zero => intro k acc _ _ v h1 h2; omega
  | succ f ih =>
    intro k acc hacc h v h1 h2
    simp only [goV, Bool.and_eq_true, decide_eq_true_eq] at h
    have hs := hsum_split b m k l
    have hc : (l.filter fun x => decide (min x m = k)).length < b :=
      lt_of_le_of_lt (List.length_filter_le _ _) hb
    have hmod : hsum b m k l % b = (l.filter fun x => decide (min x m = k)).length := by
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hdiv : hsum b m k l / b = hsum b m (k + 1) l := by
      rw [hs, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
    rw [hmod] at h
    rw [hdiv] at h
    have hk := length_filter_lt_succ m k l
    by_cases hv : v = k
    · subst hv; omega
    · exact ih (k + 1) _ (by rw [hk, hacc]) h.2 v (by omega) (by omega)

/-- Goodness test: one big-number histogram, then `m` digit steps. -/
def goodB3 (m : ℕ) (l : List ℕ) : Bool := goV (m + 1) m 0 0 (hsum0 (m + 1) m l)

theorem goodList_of_goodB3 {m : ℕ} {lam : ℕ → ℕ} (h : goodB3 m ((List.range m).map lam) = true) :
    GoodList m lam := by
  intro v
  rw [card_filter_range_eq]
  have hlen : ((List.range m).filter fun x => decide (lam x ≤ v)).length =
      (((List.range m).map lam).filter fun x => decide (x ≤ v)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hlen]
  by_cases hv : v < m
  · unfold goodB3 at h
    rw [hsum0_eq] at h
    have := goV_sound (m + 1) m ((List.range m).map lam) (by simp) m 0 0 (by simp) h v
      (Nat.zero_le _) (by omega)
    refine le_trans (le_of_eq ?_) this
    congr 1
    apply List.filter_congr
    intro x _
    simp only [decide_eq_decide]
    omega
  · calc _ ≤ ((List.range m).map lam).length := List.length_filter_le _ _
      _ = m := by simp
      _ ≤ v := by omega

end Cn
end Erdos883
