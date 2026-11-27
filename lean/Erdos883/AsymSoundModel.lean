import Erdos883.MidSpec
import Erdos883.AsymReduce
import Erdos883.AsymZexc

/-!
# Asymptotic soundness (G1), part 0: the CRT table model as a mid-range `Model`

For `n < P7 = 37,182,145` every `x ≤ n` has `ρ₅(x) ≥ 1/2` and large-prime part `h(x) ≥ 9/10`, so
`ρ₅(x) ≥ certV(x) = max(1/2, (9/10) ρ₃₁(sig x))`.  The CRT counts (`crt_units_thr`, `crt_T_thr`)
then bound `#{ρ₅ < y}` by the model mass of `{certV < y}` plus an atom `533` (units) resp. `400`
(`T`).  A **value table** `VL = [(v₀,m₀), …]` (strictly increasing values, `v₀ = 1/2`) that
dominates the signature masses (checked by the kernel, `tabChk`) gives a `Mid.Model`
(`tabModel`) that is `ModelValid` on every interval `I` with `N₂ < P7` and atoms
`aU ≥ 533·u₁`, `aT ≥ 400·u₁` (`tabModel_valid`).  This lets the whole mid-range machinery
(F4–F6) run on intervals above `81,578`.
-/

namespace Erdos883.AsymSound

open Finset Erdos883.Sieve Erdos883.Asym Erdos883.Mid

/-! ## The table model -/

/-- Quantile of a value table: the first value `v` whose cumulative mass `a + acc + tot·m`
reaches `s`, else the default `d`. -/
def Qr (a tot s d : ℚ) : List (ℚ × ℚ) → ℚ → ℚ
  | [], _ => d
  | p :: r, acc => if s ≤ a + (acc + tot * p.2) then p.1 else Qr a tot s d r (acc + tot * p.2)

/-- Mass function of a value table: `0` for `y ≤ 1/2`, else `a + tot·Σ_{v < y} m`. -/
def FmL (VL : List (ℚ × ℚ)) (a tot y : ℚ) : ℚ :=
  if y ≤ 1 / 2 then 0 else a + tot * ((VL.filter (fun p => decide (p.1 < y))).map Prod.snd).sum

/-- The table model with unit atom `aU` and `T` atom `aT` (masses `2` and `1`). -/
def tabModel (VL : List (ℚ × ℚ)) (aU aT : ℚ) : Model where
  QU := fun s => Qr aU 2 s (9 / 10) VL 0
  QT := fun s => Qr aT 1 s (9 / 10) VL 0
  FU := FmL VL aU 2
  FT := FmL VL aT 1

/-- Mass of the table entries with value `< y`. -/
def gsum (L : List (ℚ × ℚ)) (y : ℚ) : ℚ := ((L.filter (fun p => decide (p.1 < y))).map Prod.snd).sum

lemma gsum_nil (y : ℚ) : gsum [] y = 0 := rfl

lemma gsum_cons (p : ℚ × ℚ) (L : List (ℚ × ℚ)) (y : ℚ) :
    gsum (p :: L) y = (if p.1 < y then p.2 else 0) + gsum L y := by
  unfold gsum
  by_cases h : p.1 < y
  · simp [List.filter_cons, h]
  · simp [List.filter_cons, h]

lemma gsum_eq_zero {L : List (ℚ × ℚ)} {y : ℚ} (h : ∀ p ∈ L, y ≤ p.1) : gsum L y = 0 := by
  induction L with
  | nil => rfl
  | cons p r ih =>
    rw [gsum_cons, if_neg (not_lt.2 (h p (by simp))), ih (fun q hq => h q (by simp [hq]))]
    simp

lemma gsum_cons_le {p : ℚ × ℚ} (hp : 0 ≤ p.2) (L : List (ℚ × ℚ)) (y : ℚ) :
    gsum (p :: L) y ≤ p.2 + gsum L y := by
  rw [gsum_cons]; split_ifs <;> linarith

lemma gsum_nonneg {L : List (ℚ × ℚ)} (h : ∀ p ∈ L, 0 ≤ p.2) (y : ℚ) : 0 ≤ gsum L y := by
  induction L with
  | nil => exact le_rfl
  | cons p r ih =>
    rw [gsum_cons]
    have := ih (fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    split_ifs <;> linarith

lemma Qr_mem (a tot s d : ℚ) : ∀ (L : List (ℚ × ℚ)) (acc : ℚ),
    Qr a tot s d L acc = d ∨ ∃ p ∈ L, Qr a tot s d L acc = p.1
  | [], _ => Or.inl rfl
  | p :: r, acc => by
    unfold Qr
    split_ifs
    · exact Or.inr ⟨p, by simp, rfl⟩
    · rcases Qr_mem a tot s d r (acc + tot * p.2) with h | ⟨q, hq, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by simp [hq], h⟩

lemma Qr_nonneg {a tot s d : ℚ} {L : List (ℚ × ℚ)} (hd : 0 ≤ d) (hL : ∀ p ∈ L, 0 ≤ p.1)
    (acc : ℚ) : 0 ≤ Qr a tot s d L acc := by
  rcases Qr_mem a tot s d L acc with h | ⟨p, hp, h⟩
  · rw [h]; exact hd
  · rw [h]; exact hL p hp

/-- Strictly increasing values. -/
def SortedV (L : List (ℚ × ℚ)) : Prop := L.Pairwise (fun p q => p.1 < q.1)

lemma Qr_ge {a tot s d : ℚ} {L : List (ℚ × ℚ)} {lo : ℚ} (hd : lo ≤ d) (hL : ∀ p ∈ L, lo ≤ p.1)
    (acc : ℚ) : lo ≤ Qr a tot s d L acc := by
  rcases Qr_mem a tot s d L acc with h | ⟨p, hp, h⟩
  · rw [h]; exact hd
  · rw [h]; exact hL p hp

theorem Qr_mono {a tot d : ℚ} : ∀ {L : List (ℚ × ℚ)}, SortedV L → (∀ p ∈ L, p.1 ≤ d) →
    ∀ (acc s s' : ℚ), s ≤ s' → Qr a tot s d L acc ≤ Qr a tot s' d L acc
  | [], _, _, _, _, _, _ => le_rfl
  | p :: r, hs, hd, acc, s, s', hss => by
    have hs' : SortedV r := (List.pairwise_cons.1 hs).2
    have hlt : ∀ q ∈ r, p.1 < q.1 := (List.pairwise_cons.1 hs).1
    unfold Qr
    by_cases h' : s' ≤ a + (acc + tot * p.2)
    · rw [if_pos h', if_pos (hss.trans h')]
    · rw [if_neg h']
      by_cases h : s ≤ a + (acc + tot * p.2)
      · rw [if_pos h]
        exact Qr_ge (hd p (by simp)) (fun q hq => (hlt q hq).le) _
      · rw [if_neg h]
        exact Qr_mono hs' (fun q hq => hd q (by simp [hq])) _ _ _ hss

/-- The count invariant of `Qr`. -/
theorem Qr_count {a tot s d q : ℚ} (cnt : ℚ → ℚ) (hq : 0 < q) (htot : 0 ≤ tot) :
    ∀ (L : List (ℚ × ℚ)) (acc lo : ℚ), SortedV L → (∀ p ∈ L, 0 ≤ p.2) →
      (∀ p ∈ L, lo < p.1) → (∀ p ∈ L, p.1 ≤ d) → lo ≤ d → a + acc < s →
      (∀ y, lo ≤ y → cnt y ≤ q * (a + acc + tot * gsum L y)) →
      cnt (Qr a tot s d L acc) < q * s
  | [], acc, lo, _, _, _, _, hld, hs, hc => by
    have := hc d hld
    rw [gsum_nil] at this
    show cnt d < q * s
    nlinarith
  | p :: r, acc, lo, hS, hm, hlo, hd, hld, hs, hc => by
    have hS' : SortedV r := (List.pairwise_cons.1 hS).2
    have hlt : ∀ q ∈ r, p.1 < q.1 := (List.pairwise_cons.1 hS).1
    have hp0 : 0 ≤ p.2 := hm p (by simp)
    unfold Qr
    by_cases h : s ≤ a + (acc + tot * p.2)
    · rw [if_pos h]
      have h1 := hc p.1 (hlo p (by simp)).le
      rw [gsum_eq_zero (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact le_rfl
        · exact (hlt q hq).le)] at h1
      nlinarith
    · rw [if_neg h]
      push Not at h
      apply Qr_count cnt hq htot r (acc + tot * p.2) p.1 hS' (fun q hq => hm q (by simp [hq]))
        hlt (fun q hq => hd q (by simp [hq])) (hd p (by simp)) (by linarith)
      intro y hy
      have h1 := hc y ((hlo p (by simp)).le.trans hy)
      have h2 := gsum_cons_le hp0 r y
      have h3 : tot * gsum (p :: r) y ≤ tot * (p.2 + gsum r y) := mul_le_mul_of_nonneg_left h2 htot
      nlinarith

/-- Strictly increasing values (Boolean form). -/
def chainB : List (ℚ × ℚ) → Bool
  | p :: q :: r => decide (p.1 < q.1) && chainB (q :: r)
  | _ => true

theorem sortedV_of_chainB : ∀ {L : List (ℚ × ℚ)}, chainB L = true → SortedV L
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | p :: q :: r, h => by
    unfold chainB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedV_of_chainB h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.1 ih).1 x hx)

/-- Shape of a value table: head value `1/2`, strictly increasing values in `[0, 9/10]`,
nonnegative masses. -/
def shapeChk (VL : List (ℚ × ℚ)) : Bool :=
  decide ((VL.headD (0, 0)).1 = (1 / 2 : ℚ)) && !VL.isEmpty && chainB VL &&
    VL.all (fun p => decide (0 ≤ p.1) && decide (p.1 ≤ 9 / 10) && decide (0 ≤ p.2))

/-- Unpacked shape. -/
theorem shape_spec {VL : List (ℚ × ℚ)} (h : shapeChk VL = true) :
    ∃ m0 r, VL = ((1 / 2 : ℚ), m0) :: r ∧ SortedV VL ∧
      (∀ p ∈ VL, 0 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ 0 ≤ p.2) := by
  unfold shapeChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hhd, hne⟩, hch⟩, hall⟩ := h
  obtain ⟨p, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨p.2, r, ?_, sortedV_of_chainB hch, fun q hq => ?_⟩
  · simp only [List.headD_cons] at hhd
    rw [← hhd]
  · have := hall q hq
    exact ⟨this.1.1, this.1.2, this.2⟩

/-- **Quantile validity from a count bound.** If `cnt` vanishes up to `1/2` and is bounded by
`q·(a + tot·Σ_{v<y} m)` above, the table quantile satisfies the count form of validity. -/
theorem Qr_valid {VL : List (ℚ × ℚ)} (hsh : shapeChk VL = true) {a tot q : ℚ} (hq : 0 < q)
    (ha : 0 ≤ a) (htot : 0 ≤ tot) (cnt : ℚ → ℚ) (h0 : cnt (1 / 2) = 0)
    (hc : ∀ y, 1 / 2 < y → cnt y ≤ q * (a + tot * gsum VL y)) (s : ℚ) :
    cnt (Qr a tot s (9 / 10) VL 0) < max 1 (s * q) := by
  obtain ⟨m0, r, rfl, hS, hall⟩ := shape_spec hsh
  have hm0 : 0 ≤ m0 := (hall ((1 / 2 : ℚ), m0) List.mem_cons_self).2.2
  unfold Qr
  by_cases h : s ≤ a + (0 + tot * m0)
  · rw [if_pos h, h0]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
  · rw [if_neg h]
    push Not at h
    have hlt : ∀ q ∈ r, (1 / 2 : ℚ) < q.1 := (List.pairwise_cons.1 hS).1
    have := Qr_count (a := a) (s := s) (d := 9 / 10) cnt hq htot r (0 + tot * m0) (1 / 2) (List.pairwise_cons.1 hS).2
      (fun p hp => (hall p (by simp [hp])).2.2) hlt (fun p hp => (hall p (by simp [hp])).2.1)
      (by norm_num) (by linarith) (by
        intro y hy
        rcases eq_or_lt_of_le hy with rfl | hy'
        · rw [h0]
          have h1 := gsum_nonneg (fun p hp => (hall p (by simp [hp])).2.2) (1 / 2 : ℚ) (L := r)
          have : 0 ≤ a + (0 + tot * m0) + tot * gsum r (1 / 2) := by
            have := mul_nonneg htot hm0; have := mul_nonneg htot h1; linarith
          exact mul_nonneg hq.le this
        · have h1 := hc y hy'
          have h2 := gsum_cons_le (p := ((1 / 2 : ℚ), m0)) hm0 r y
          have h3 : tot * gsum ((1 / 2, m0) :: r) y ≤ tot * (m0 + gsum r y) :=
            mul_le_mul_of_nonneg_left h2 htot
          nlinarith)
    rw [mul_comm q s] at this
    exact lt_of_lt_of_le this (le_max_right _ _)

/-! ## The kernel check of the table against the signature masses -/

/-- Add `m` to entry `k` of a list (no-op if out of range). -/
def addAt : List ℚ → ℕ → ℚ → List ℚ
  | [], _, _ => []
  | b :: r, 0, m => (b + m) :: r
  | b :: r, k + 1, m => b :: addAt r k m

lemma addAt_length : ∀ (B : List ℚ) (k : ℕ) (m : ℚ), (addAt B k m).length = B.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: r, k + 1, m => by simp [addAt, addAt_length r k m]

lemma addAt_getD : ∀ (B : List ℚ) (k : ℕ) (m : ℚ) (j : ℕ), j < B.length →
    (addAt B k m).getD j 0 = B.getD j 0 + (if k = j then m else 0)
  | [], _, _, _, h => absurd h (by simp)
  | b :: r, 0, m, 0, _ => by simp [addAt]
  | b :: r, 0, m, j + 1, h => by simp [addAt]
  | b :: r, k + 1, m, 0, _ => by simp [addAt]
  | b :: r, k + 1, m, j + 1, h => by
    simp only [addAt, List.getD_cons_succ]
    rw [addAt_getD r k m j (by simpa using h)]
    simp

/-- Bucket sums of an index-tagged list. -/
def buckets (Z : List ((ℚ × ℚ) × ℕ)) (B : List ℚ) : List ℚ :=
  Z.foldl (fun B z => addAt B z.2 z.1.2) B

lemma buckets_length : ∀ (Z : List ((ℚ × ℚ) × ℕ)) (B : List ℚ), (buckets Z B).length = B.length
  | [], _ => rfl
  | z :: r, B => by
    unfold buckets; rw [List.foldl_cons]
    exact (buckets_length r _).trans (addAt_length _ _ _)

lemma buckets_getD : ∀ (Z : List ((ℚ × ℚ) × ℕ)) (B : List ℚ) (j : ℕ), j < B.length →
    (buckets Z B).getD j 0 =
      B.getD j 0 + ((Z.filter (fun pj => pj.2 == j)).map (fun pj => pj.1.2)).sum
  | [], _, _, _ => by simp [buckets]
  | z :: r, B, j, hj => by
    have h1 : buckets (z :: r) B = buckets r (addAt B z.2 z.1.2) := rfl
    rw [h1, buckets_getD r _ j (by rw [addAt_length]; exact hj), addAt_getD B _ _ j hj]
    by_cases h : z.2 = j
    · simp [List.filter_cons, h]; ring
    · simp [List.filter_cons, h]

/-- `tabChk VL ix SP`: every signature `S` (`SP` = `Box.sigPairs`, in its order) is assigned the
table entry `ix[S]` with value `≤ certV(S)`, and every entry's mass dominates the total mass of
its signatures (bucket sums computed in one pass). -/
def tabChk (VL : List (ℚ × ℚ)) (ix : List ℕ) (SP : List (ℚ × ℚ)) : Bool :=
  decide (ix.length = SP.length) &&
  (SP.zip ix).all (fun pj => decide (0 ≤ pj.1.2) && decide (pj.2 < VL.length) &&
    decide ((VL.getD pj.2 (0, 0)).1 ≤ pj.1.1)) &&
  ((buckets (SP.zip ix) (List.replicate VL.length 0)).zip VL).all (fun bp => decide (bp.1 ≤ bp.2.2))

lemma gsum_eq_map (L : List (ℚ × ℚ)) (y : ℚ) :
    gsum L y = (L.map (fun p => if p.1 < y then p.2 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons p r ih => rw [gsum_cons, ih, List.map_cons, List.sum_cons]

lemma gsum_eq_range (L : List (ℚ × ℚ)) (y : ℚ) :
    gsum L y = ∑ j ∈ range L.length,
      (if (L.getD j (0, 0)).1 < y then (L.getD j (0, 0)).2 else 0) := by
  induction L with
  | nil => rfl
  | cons p r ih =>
    rw [gsum_cons, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- Regrouping a list sum by an index assignment. -/
lemma regroup (N : ℕ) (g : ℕ → ℚ) : ∀ (Z : List ((ℚ × ℚ) × ℕ)), (∀ z ∈ Z, z.2 < N) →
    (Z.map (fun z => g z.2 * z.1.2)).sum =
      ∑ j ∈ range N, g j * ((Z.filter (fun z => z.2 == j)).map (fun z => z.1.2)).sum
  | [], _ => by simp
  | z :: r, hZ => by
    rw [List.map_cons, List.sum_cons, regroup N g r (fun w hw => hZ w (by simp [hw]))]
    have hz : z.2 ∈ range N := mem_range.2 (hZ z (by simp))
    have : ∑ j ∈ range N, g j * ((z :: r).filter (fun w => w.2 == j) |>.map (fun w => w.1.2)).sum =
        ∑ j ∈ range N, (g j * (if z.2 = j then z.1.2 else 0) +
          g j * ((r.filter (fun w => w.2 == j)).map (fun w => w.1.2)).sum) := by
      apply sum_congr rfl
      intro j _
      by_cases h : z.2 = j
      · simp [List.filter_cons, h]; ring
      · simp [List.filter_cons, h]
    rw [this, sum_add_distrib]
    congr 1
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range N) z.2 (fun j => g j * z.1.2), if_pos hz]

/-- Generic domination of filtered sums under an index assignment. -/
theorem sum_dom (P VL : List (ℚ × ℚ)) (ix : List ℕ) (hlen : ix.length = P.length)
    (h1 : ∀ pj ∈ P.zip ix, 0 ≤ pj.1.2 ∧ pj.2 < VL.length ∧ (VL.getD pj.2 (0, 0)).1 ≤ pj.1.1)
    (h2 : ∀ j < VL.length,
      (((P.zip ix).filter (fun pj => pj.2 == j)).map (fun pj => pj.1.2)).sum ≤ (VL.getD j (0, 0)).2)
    (y : ℚ) : gsum P y ≤ gsum VL y := by
  set Z := P.zip ix with hZ
  have hPZ : P = Z.map Prod.fst := by rw [hZ, List.map_fst_zip]; omega
  set g : ℕ → ℚ := fun j => if (VL.getD j (0, 0)).1 < y then 1 else 0 with hg
  have step1 : gsum P y ≤ (Z.map (fun z => g z.2 * z.1.2)).sum := by
    rw [hPZ, gsum_eq_map, List.map_map]
    apply List.sum_le_sum
    intro z hz
    obtain ⟨hpos, -, hle⟩ := h1 z hz
    simp only [Function.comp, hg]
    split_ifs with ha hb
    · simp
    · exact absurd (lt_of_le_of_lt hle ha) hb
    · simpa using hpos
    · simp
  rw [regroup VL.length g Z (fun z hz => (h1 z hz).2.1)] at step1
  refine step1.trans ?_
  rw [gsum_eq_range]
  apply sum_le_sum
  intro j hj
  simp only [hg]
  split_ifs
  · rw [one_mul]; exact h2 j (mem_range.1 hj)
  · simp

/-- The table check gives domination of the signature masses. -/
theorem tabChk_dom {VL : List (ℚ × ℚ)} {ix : List ℕ} {SP : List (ℚ × ℚ)}
    (h : tabChk VL ix SP = true) (hSP : SP = Box.sigPairs) (y : ℚ) :
    gsum Box.sigPairs y ≤ gsum VL y := by
  subst hSP
  unfold tabChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, h1⟩, h2⟩ := h
  refine sum_dom Box.sigPairs VL ix hl (fun pj hpj => ?_) (fun j hj => ?_) y
  · have := h1 pj hpj
    exact ⟨this.1.1, this.1.2, this.2⟩
  · set B := buckets (Box.sigPairs.zip ix) (List.replicate VL.length 0) with hB
    have hBl : B.length = VL.length := by rw [hB, buckets_length, List.length_replicate]
    have hg := buckets_getD (Box.sigPairs.zip ix) (List.replicate VL.length 0) j
      (by rw [List.length_replicate]; exact hj)
    rw [← hB] at hg
    have hz : (B.getD j 0, VL.getD j (0, 0)) ∈ B.zip VL := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
      have : (B.zip VL)[j]'(by simp [hBl, hj]) = (B[j]'(by omega), VL[j]) := by simp
      rw [← this]; exact List.getElem_mem _
    have := h2 _ hz
    rw [hg] at this
    have h0 : (List.replicate VL.length (0 : ℚ)).getD j 0 = 0 := by simp
    rw [h0, zero_add] at this
    exact this

/-! ## Count bounds below `P7` from the CRT counts -/

lemma exists_thr (c : ℚ) : ∃ t, thrFam t = P31.powerset.filter (fun S => rhoS S < c) := by
  classical
  set V := (P31.powerset.filter (fun S => rhoS S < c)).image rhoS with hV
  by_cases hne : V.Nonempty
  · refine ⟨V.max' hne, ?_⟩
    ext S
    simp only [thrFam, mem_filter]
    constructor
    · rintro ⟨hS, hle⟩
      refine ⟨hS, lt_of_le_of_lt hle ?_⟩
      obtain ⟨T, hT, hTe⟩ := mem_image.1 (V.max'_mem hne)
      rw [← hTe]; exact (mem_filter.1 hT).2
    · rintro ⟨hS, hlt⟩
      exact ⟨hS, V.le_max' _ (mem_image.2 ⟨S, mem_filter.2 ⟨hS, hlt⟩, rfl⟩)⟩
  · refine ⟨-1, ?_⟩
    ext S
    simp only [thrFam, mem_filter]
    constructor
    · rintro ⟨hS, hle⟩
      have := rhoS_nonneg S; linarith
    · rintro ⟨hS, hlt⟩
      exact absurd ⟨rhoS S, mem_image.2 ⟨S, mem_filter.2 ⟨hS, hlt⟩, rfl⟩⟩ hne

/-- The model mass of `{ρ₃₁ < 10y/9}` is the signature-table mass below `y` (`y > 1/2`). -/
lemma mass_eq_gsum {y : ℚ} (hy : 1 / 2 < y) {t : ℚ}
    (ht : thrFam t = P31.powerset.filter (fun S => rhoS S < 10 / 9 * y)) :
    mass (thrFam t) = gsum Box.sigPairs y := by
  rw [gsum_eq_map, Box.sigPairs, tab_map, tab_sum ps31 ps31_nodup]
  unfold mass
  apply sum_congr rfl
  intro S hS
  simp only [ind, ht, mem_filter]
  have e : (max (1 / 2) (9 / 10 * rhoS S) < y) ↔ rhoS S < 10 / 9 * y := by
    rw [max_lt_iff]; constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; exact ⟨hy, by linarith⟩
  by_cases h : rhoS S < 10 / 9 * y
  · rw [if_pos ⟨hS, h⟩, if_pos (e.2 h)]; push_cast; ring
  · rw [if_neg (fun hh => h hh.2), if_neg (fun hh => h (e.1 hh))]; push_cast; ring

lemma sig_lt_of {x : ℕ} (hx0 : x ≠ 0) (hx : x < 37182145) {y : ℚ} (h : rho5 x < y) :
    rhoS (sig x) < 10 / 9 * y := by
  have h1 := rho5_eq_mul x hx0
  have h2 := hTail_ge hx0 (by omega)
  have h3 := rhoS_nonneg (sig x)
  have : 9 / 10 * rhoS (sig x) ≤ rho5 x := by rw [h1]; nlinarith
  linarith

lemma cnt_half_U {n : ℕ} (hn : n < 37182145) :
    (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < 1 / 2} : ℚ) = 0 := by
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro x hx ⟨_, h⟩
  have := rho5_ge_half (x := x) (by have := (mem_Icc.1 hx).1; omega)
    (by have := (mem_Icc.1 hx).2; omega)
  linarith

lemma cnt_half_T {n : ℕ} (hn : n < 37182145) :
    (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < 1 / 2} : ℚ) = 0 := by
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro x hx ⟨_, h⟩
  have := rho5_ge_half (x := x) (by have := (mem_Icc.1 hx).1; omega)
    (by have := (mem_Icc.1 hx).2; omega)
  linarith

lemma cnt_sub {n : ℕ} (hn : n < 37182145) (P : ℕ → Prop) [DecidablePred P] {y t : ℚ}
    (ht : thrFam t = P31.powerset.filter (fun S => rhoS S < 10 / 9 * y)) :
    (#{x ∈ Icc 1 n | P x ∧ rho5 x < y} : ℚ) ≤ (cntF n P (thrFam t) : ℚ) := by
  unfold cntF
  have : {x ∈ Icc 1 n | P x ∧ rho5 x < y} ⊆ {x ∈ Icc 1 n | P x ∧ sig x ∈ thrFam t} := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.1, ?_⟩
    have hx0 : x ≠ 0 := by have := (mem_Icc.1 hx.1).1; omega
    have hxn : x < 37182145 := by have := (mem_Icc.1 hx.1).2; omega
    rw [ht, mem_filter, mem_powerset]
    exact ⟨sig_subset x, sig_lt_of hx0 hxn hx.2.2⟩
  exact_mod_cast card_le_card this

/-- Units: `#{ρ₅ < y} ≤ (n/6)(aU + 2·Σ_{v<y} m)` for `y > 1/2`, `n < P7`, `aU·n ≥ 3198`. -/
theorem cnt_U_le {VL : List (ℚ × ℚ)} {ix : List ℕ} {SP : List (ℚ × ℚ)} (hchk : tabChk VL ix SP = true) (hSP : SP = Box.sigPairs) {n : ℕ}
    (hn : n < 37182145) (hn0 : 0 < n) {aU : ℚ} (haU : 533 * (6 / (n : ℚ)) ≤ aU) {y : ℚ}
    (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aU + 2 * gsum VL y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_sub hn Uc ht
  have h2 := crt_units_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  have h3 := tabChk_dom hchk hSP y
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (533 : ℚ) ≤ (n : ℚ) / 6 * aU := by
    have := mul_le_mul_of_nonneg_left haU (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (533 * (6 / n)) = 533 by field_simp] at this
    exact this
  have h5 : (n : ℚ) / 3 * gsum Box.sigPairs y ≤ (n : ℚ) / 3 * gsum VL y :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- `T`: `#{ρ₅ < y} ≤ (n/6)(aT + Σ_{v<y} m)` for `y > 1/2`, `n < P7`, `aT·n ≥ 2400`. -/
theorem cnt_T_le {VL : List (ℚ × ℚ)} {ix : List ℕ} {SP : List (ℚ × ℚ)} (hchk : tabChk VL ix SP = true) (hSP : SP = Box.sigPairs) {n : ℕ}
    (hn : n < 37182145) (hn0 : 0 < n) {aT : ℚ} (haT : 400 * (6 / (n : ℚ)) ≤ aT) {y : ℚ}
    (hy : 1 / 2 < y) :
    (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ) ≤ (n : ℚ) / 6 * (aT + 1 * gsum VL y) := by
  obtain ⟨t, ht⟩ := exists_thr (10 / 9 * y)
  have h1 := cnt_sub hn Tc ht
  have h2 := crt_T_thr n t
  rw [abs_le] at h2
  rw [mass_eq_gsum hy ht] at h2
  have h3 := tabChk_dom hchk hSP y
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have h4 : (400 : ℚ) ≤ (n : ℚ) / 6 * aT := by
    have := mul_le_mul_of_nonneg_left haT (show (0:ℚ) ≤ n / 6 by positivity)
    rw [show (n : ℚ) / 6 * (400 * (6 / n)) = 400 by field_simp] at this
    exact this
  have h5 : (n : ℚ) / 6 * gsum Box.sigPairs y ≤ (n : ℚ) / 6 * gsum VL y :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-! ## Validity of the table model -/

/-- **The table model is valid on every interval below `P7`** (atoms `533 u₁`, `400 u₁`). -/
theorem tabModel_valid {VL : List (ℚ × ℚ)} {ix : List ℕ} {SP : List (ℚ × ℚ)} (hsh : shapeChk VL = true)
    (hchk : tabChk VL ix SP = true) (hSP : SP = Box.sigPairs) {I : Iv} (hN1 : 0 < I.N1) (hN2 : I.N2 < 37182145) :
    ModelValid I (tabModel VL (533 * I.u1) (400 * I.u1)) := by
  obtain ⟨m0, r, hVL, hS, hall⟩ := shape_spec hsh
  have hv0 : ∀ p ∈ VL, 0 ≤ p.1 := fun p hp => (hall p hp).1
  have hvd : ∀ p ∈ VL, p.1 ≤ 9 / 10 := fun p hp => (hall p hp).2.1
  have hu1 : 0 ≤ I.u1 := by unfold Iv.u1; positivity
  refine ⟨fun s => Qr_nonneg (by norm_num) hv0 0, fun s s' hss => Qr_mono hS hvd 0 s s' hss,
    fun s => Qr_nonneg (by norm_num) hv0 0, fun s s' hss => Qr_mono hS hvd 0 s s' hss, ?_⟩
  intro n hn
  have hnP : n < 37182145 := lt_of_le_of_lt hn.2 hN2
  have hn0 : 0 < n := lt_of_lt_of_le hN1 hn.1
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn0
  have hq : (0 : ℚ) < n / 6 := by positivity
  have hun : 6 / (n : ℚ) ≤ I.u1 := by
    unfold Iv.u1
    apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hN1)
    exact_mod_cast hn.1
  have haU : 533 * (6 / (n : ℚ)) ≤ 533 * I.u1 := by linarith
  have haT : 400 * (6 / (n : ℚ)) ≤ 400 * I.u1 := by linarith
  refine ⟨fun s => ?_, fun s => ?_, fun y => ?_, fun y => ?_⟩
  · exact Qr_valid hsh hq (by positivity) (by norm_num)
      (fun y => (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ)) (cnt_half_U hnP)
      (fun y hy => cnt_U_le hchk hSP hnP hn0 haU hy) s
  · exact Qr_valid hsh hq (by positivity) (by norm_num)
      (fun y => (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ)) (cnt_half_T hnP)
      (fun y hy => cnt_T_le hchk hSP hnP hn0 haT hy) s
  · show _ ≤ _ * FmL VL (533 * I.u1) 2 y
    unfold FmL
    split_ifs with hy
    · have : {x ∈ Icc 1 n | Uc x ∧ rho5 x < y} ⊆ {x ∈ Icc 1 n | Uc x ∧ rho5 x < 1 / 2} :=
        fun x hx => by
          rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 hy⟩
      have h1 : (#{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} : ℚ) ≤
          #{x ∈ Icc 1 n | Uc x ∧ rho5 x < 1 / 2} := by exact_mod_cast card_le_card this
      rw [cnt_half_U hnP] at h1; rw [mul_zero]; exact h1
    · exact cnt_U_le hchk hSP hnP hn0 haU (lt_of_not_ge hy)
  · show _ ≤ _ * FmL VL (400 * I.u1) 1 y
    unfold FmL
    split_ifs with hy
    · have : {x ∈ Icc 1 n | Tc x ∧ rho5 x < y} ⊆ {x ∈ Icc 1 n | Tc x ∧ rho5 x < 1 / 2} :=
        fun x hx => by
          rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 hy⟩
      have h1 : (#{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} : ℚ) ≤
          #{x ∈ Icc 1 n | Tc x ∧ rho5 x < 1 / 2} := by exact_mod_cast card_le_card this
      rw [cnt_half_T hnP] at h1; rw [mul_zero]; exact h1
    · exact cnt_T_le hchk hSP hnP hn0 haT (lt_of_not_ge hy)

end Erdos883.AsymSound
