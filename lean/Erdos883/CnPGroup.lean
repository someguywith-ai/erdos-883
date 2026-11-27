import Erdos883.CnPCheck

/-!
# Mode P of C(n), agent L10: grouped (coarse) leaf evaluation

Instead of evaluating all `m` model demands of a leaf, the demands are cut into contiguous groups
(at most `G` per segment). Each group gets one value: the product-form bound at the *envelope*
descriptors (the smallest rank any socket of the group can have, via `ilIdx_ge`). Then
`goodW` (a Hall test on `(range, value)` pairs, `goodList_of_groups`) replaces `goodB3`.
Cost per leaf: `O(#groups)` bound evaluations instead of `O(m)`.

Soundness reuses `modelP_le` (any descriptors) and `BoxOK` / `boxOK_split*` /
`statement_of_boxOK` from Erdos883/CnPCheck.lean.
-/

namespace Erdos883
namespace CnP

open Finset Assembly Erdos883.Cn Erdos883.Sieve

/-! ## Weighted Hall test -/

/-- Total size of the groups `(d1, d2, val)` with `val ≤ v`. -/
def cntLe (gs : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((gs.filter fun g => decide (g.2.2 ≤ v)).map fun g => g.2.1 + 1 - g.1).sum

def goodW (gs : List (ℕ × ℕ × ℕ)) : Bool := gs.all fun g => decide (cntLe gs g.2.2 ≤ g.2.2)

/-- Only groups with value `< m` matter. -/
def goodWm (m : ℕ) (gs : List (ℕ × ℕ × ℕ)) : Bool :=
  goodW (gs.filter fun g => decide (g.2.2 < m))

theorem card_foldr_le (l : List (ℕ × ℕ × ℕ)) :
    (l.foldr (fun g acc => Icc g.1 g.2.1 ∪ acc) ∅).card ≤ (l.map fun g => g.2.1 + 1 - g.1).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc]; omega

theorem mem_foldr {l : List (ℕ × ℕ × ℕ)} {d : ℕ} {g : ℕ × ℕ × ℕ} (hg : g ∈ l) (h1 : g.1 ≤ d)
    (h2 : d ≤ g.2.1) : d ∈ l.foldr (fun g acc => Icc g.1 g.2.1 ∪ acc) ∅ := by
  induction l with
  | nil => simp at hg
  | cons g' l ih =>
    simp only [List.foldr_cons, mem_union, mem_Icc]
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (ih hg)

theorem card_le_cntLe {m : ℕ} {lam : ℕ → ℕ} (gs : List (ℕ × ℕ × ℕ))
    (hcov : ∀ d < m, ∃ g ∈ gs, g.1 ≤ d ∧ d ≤ g.2.1 ∧ g.2.2 ≤ lam d) (v : ℕ) :
    ((range m).filter fun d => lam d ≤ v).card ≤ cntLe gs v := by
  classical
  have hsub : (range m).filter (fun d => lam d ≤ v) ⊆
      (gs.filter fun g => decide (g.2.2 ≤ v)).foldr (fun g acc => Icc g.1 g.2.1 ∪ acc) ∅ := by
    intro d hd
    rw [mem_filter, mem_range] at hd
    obtain ⟨g, hg, h1, h2, h3⟩ := hcov d hd.1
    exact mem_foldr (List.mem_filter.2 ⟨hg, by simpa using h3.trans hd.2⟩) h1 h2
  exact (card_le_card hsub).trans (card_foldr_le _)

theorem cntLe_le (gs : List (ℕ × ℕ × ℕ)) (hgood : goodW gs = true) (v : ℕ) : cntLe gs v ≤ v := by
  classical
  by_cases hne : (gs.filter fun g => decide (g.2.2 ≤ v)) = []
  · unfold cntLe; rw [hne]; simp
  · obtain ⟨g0, hg0, hmax⟩ := Finset.exists_max_image
      (gs.filter fun g => decide (g.2.2 ≤ v)).toFinset (fun g => g.2.2)
      (by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨x, List.mem_toFinset.2 hx⟩)
    rw [List.mem_toFinset, List.mem_filter] at hg0
    have hv0 : g0.2.2 ≤ v := by simpa using hg0.2
    have heq : cntLe gs v = cntLe gs g0.2.2 := by
      unfold cntLe
      congr 2
      apply List.filter_congr
      intro g hg
      simp only [decide_eq_decide]
      constructor
      · intro h
        exact hmax g (List.mem_toFinset.2 (List.mem_filter.2 ⟨hg, by simpa using h⟩))
      · intro h; exact h.trans hv0
    have := hgood
    simp only [goodW, List.all_eq_true, decide_eq_true_eq] at this
    rw [heq]
    exact (this g0 hg0.1).trans hv0

theorem goodList_of_groups {m : ℕ} {lam : ℕ → ℕ} (gs : List (ℕ × ℕ × ℕ))
    (hcov : ∀ d < m, ∃ g ∈ gs, g.1 ≤ d ∧ d ≤ g.2.1 ∧ g.2.2 ≤ lam d) (hgood : goodW gs = true) :
    GoodList m lam :=
  fun v => (card_le_cntLe gs hcov v).trans (cntLe_le gs hgood v)

theorem cntLe_filter_lt (gs : List (ℕ × ℕ × ℕ)) {m v : ℕ} (hv : v < m) :
    cntLe gs v = cntLe (gs.filter fun g => decide (g.2.2 < m)) v := by
  unfold cntLe
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro g _
  by_cases h : g.2.2 ≤ v
  · have h' : g.2.2 < m := by omega
    simp [h, h']
  · simp [h]

/-- Only groups with value `< m` need to be tested. -/
theorem goodList_of_groups_lt {m : ℕ} {lam : ℕ → ℕ} (gs : List (ℕ × ℕ × ℕ))
    (hcov : ∀ d < m, ∃ g ∈ gs, g.1 ≤ d ∧ d ≤ g.2.1 ∧ g.2.2 ≤ lam d) (hgood : goodWm m gs = true) :
    GoodList m lam := by
  intro v
  by_cases hv : m ≤ v
  · exact (card_le_card (filter_subset _ _)).trans ((card_range m).le.trans hv)
  · refine (card_le_cntLe gs hcov v).trans ?_
    rw [cntLe_filter_lt gs (by omega : v < m)]
    exact cntLe_le _ hgood v

/-! ## Contiguous partitions -/

def contig : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], a, m => decide (m ≤ a)
  | g :: gs, a, m => decide (g.1 = a ∧ g.1 ≤ g.2.1) && contig gs (g.2.1 + 1) m

theorem contig_cover : ∀ (gs : List (ℕ × ℕ × ℕ)) (a m : ℕ), contig gs a m = true →
    ∀ d, a ≤ d → d < m → ∃ g ∈ gs, g.1 ≤ d ∧ d ≤ g.2.1 := by
  intro gs
  induction gs with
  | nil => intro a m h d h1 h2; simp [contig] at h; omega
  | cons g gs ih =>
    intro a m h d h1 h2
    simp only [contig, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hd : d ≤ g.2.1
    · exact ⟨g, List.mem_cons_self, by omega, hd⟩
    · obtain ⟨g', hg', h3, h4⟩ := ih _ m h.2 d (by omega) h2
      exact ⟨g', List.mem_cons_of_mem _ hg', h3, h4⟩

/-- Pieces of `[a, b)` of size `s` (unverified helper; the result is checked by `contig`). -/
def chunks : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | f + 1, a, b, s => if a < b then (a, min (a + s) b - 1) :: chunks f (min (a + s) b) b s else []

/-- The same pieces, generated arithmetically (at most `G` of them). -/
def chunksA (G a b : ℕ) : List (ℕ × ℕ) :=
  let s := (b - a + G - 1) / G
  ((List.range G).filter fun i => decide (a + i * s < b)).map fun i =>
    (a + i * s, min (a + (i + 1) * s) b - 1)

def piecesOf (G : ℕ) : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (if a < b then chunksA G a b else []) ++ piecesOf G (b :: rest)
  | _ => []

/-- Strictly increasing sub-list (greedy). -/
def incrAux : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, p => if p < x then x :: incrAux xs x else incrAux xs p

/-- Groups for a leaf of size `m` with block length `t` (cut points `0, 1, t-1, t, t+1, m`). -/
def groupsOf (G m t : ℕ) : List (ℕ × ℕ) :=
  piecesOf G (0 :: incrAux ([1, t - 1, t, t + 1].filter fun c => decide (c < m)) 0 ++ [m])

/-! ## Envelope descriptors -/

theorem ilIdx_ge {L k k1 k2 : ℕ} (h1 : k1 ≤ k) (h2 : k ≤ k2) :
    min (k1 / 2) (L - 1 - k2 / 2) ≤ ilIdx L k := by
  unfold ilIdx
  split_ifs
  · have : k / 2 ≤ k2 / 2 := Nat.div_le_div_right h2
    omega
  · have : k1 / 2 ≤ k / 2 := Nat.div_le_div_right h1
    omega

def envTU (NT r1 k0 j t X i1 i2 : ℕ) : Bool × ℕ :=
  if i1 < t then (true, if i1 = 0 then X else NT - r1 - t + min ((i1 - 1) / 2) (t - 1 - 1 - (i2 - 1) / 2))
  else (false, k0 - j + min ((j - 1 - (i2 - t)) / 2) (j - 1 - (j - 1 - (i1 - t)) / 2))

def regTU (t j i1 i2 : ℕ) : Bool :=
  decide (i1 ≤ i2 ∧ ((i1 = 0 ∧ i2 = 0 ∧ 1 ≤ t) ∨ (1 ≤ i1 ∧ i2 < t) ∨ (t ≤ i1 ∧ i2 < t + j)))

theorem envTU_le {NT r1 k0 j t X i1 i2 i : ℕ} (hr : regTU t j i1 i2 = true) (h1 : i1 ≤ i)
    (h2 : i ≤ i2) : (envTU NT r1 k0 j t X i1 i2).1 = (bmTU NT r1 k0 j t X i).1 ∧
      (envTU NT r1 k0 j t X i1 i2).2 ≤ (bmTU NT r1 k0 j t X i).2 := by
  simp only [regTU, decide_eq_true_eq] at hr
  unfold envTU bmTU
  rcases hr.2 with ⟨ha, hb, hc⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · subst ha; have : i = 0 := by omega
    subst this; simp [show 0 < t by omega]
  · rw [if_pos (by omega : i1 < t), if_pos (by omega : i < t), if_neg (by omega : i1 ≠ 0),
      if_neg (by omega : i ≠ 0)]
    refine ⟨rfl, ?_⟩
    have := ilIdx_ge (L := t - 1) (k := i - 1) (k1 := i1 - 1) (k2 := i2 - 1) (by omega) (by omega)
    simp only
    omega
  · rw [if_neg (by omega : ¬ i1 < t), if_neg (by omega : ¬ i < t)]
    refine ⟨rfl, ?_⟩
    have := ilIdx_ge (L := j) (k := j - 1 - (i - t)) (k1 := j - 1 - (i2 - t))
      (k2 := j - 1 - (i1 - t)) (by omega) (by omega)
    simp only
    omega

def envUU (NT r1 k0 j t Y i1 i2 : ℕ) : Bool × ℕ :=
  if i1 = 0 then (false, Y)
  else if i1 ≤ t then (true, NT - r1 - t + min ((i1 - 1) / 2) (t - 1 - (i2 - 1) / 2))
  else (false, xsM k0 j (min ((j - 2 - (i2 - 1 - t)) / 2) (j - 1 - 1 - (j - 2 - (i1 - 1 - t)) / 2)))

def regUU (t j k0 i1 i2 : ℕ) : Bool :=
  decide (i1 ≤ i2 ∧ j ≤ k0 ∧ 2 ≤ j ∧
    ((i1 = 0 ∧ i2 = 0) ∨ (1 ≤ i1 ∧ i2 ≤ t) ∨ (t < i1 ∧ i2 ≤ t + j - 1)))

theorem xsM_mono {k0 j q q' : ℕ} (hj : j ≤ k0) (hq : q ≤ q') (hq' : q' ≤ j - 1) :
    xsM k0 j q ≤ xsM k0 j q' := by
  unfold xsM; split_ifs <;> omega

theorem envUU_le {NT r1 k0 j t Y i1 i2 i : ℕ} (hr : regUU t j k0 i1 i2 = true) (h1 : i1 ≤ i)
    (h2 : i ≤ i2) : (envUU NT r1 k0 j t Y i1 i2).1 = (bmUU NT r1 k0 j t Y i).1 ∧
      (envUU NT r1 k0 j t Y i1 i2).2 ≤ (bmUU NT r1 k0 j t Y i).2 := by
  simp only [regUU, decide_eq_true_eq] at hr
  obtain ⟨-, hjk, hj2, hr⟩ := hr
  unfold envUU bmUU
  rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · subst ha; have : i = 0 := by omega
    subst this; simp
  · rw [if_neg (by omega : i1 ≠ 0), if_neg (by omega : i ≠ 0), if_pos (by omega : i1 ≤ t),
      if_pos (by omega : i ≤ t)]
    refine ⟨rfl, ?_⟩
    have := ilIdx_ge (L := t) (k := i - 1) (k1 := i1 - 1) (k2 := i2 - 1) (by omega) (by omega)
    simp only
    omega
  · rw [if_neg (by omega : i1 ≠ 0), if_neg (by omega : i ≠ 0), if_neg (by omega : ¬ i1 ≤ t),
      if_neg (by omega : ¬ i ≤ t)]
    refine ⟨rfl, ?_⟩
    have hil := ilIdx_ge (L := j - 1) (k := j - 2 - (i - 1 - t)) (k1 := j - 2 - (i2 - 1 - t))
      (k2 := j - 2 - (i1 - 1 - t)) (by omega) (by omega)
    have hlt := ilIdx_lt (L := j - 1) (k := j - 2 - (i - 1 - t)) (by omega)
    simp only
    exact xsM_mono hjk (by simpa using hil) (by omega)

/-! ## Grouped leaves -/

/-- One model entry from its kind and its two socket descriptors. -/
def entryP (nL W2 QU QT D1 pen : ℕ) (isE : Bool) (P Q : Bool × ℕ) : ℕ :=
  if isE = true then lbE nL W2 (qd QU QT P) (qd QU QT Q) - D1
  else if P.1 = false ∧ Q.1 = false then
    (lbEv nL W2 (qd QU QT P) (qd QU QT Q) - D1) + (lbT nL W2 (qd QU QT P) (qd QU QT Q) - pen)
  else 0

theorem modelP_eq_entry (nL W2 QU QT D1 pen tE : ℕ) (bm : ℕ → Bool × ℕ) (d : ℕ) :
    modelP nL W2 QU QT D1 pen tE bm d = entryP nL W2 QU QT D1 pen (decide (d < tE)) (bm d) (bm (d + 1)) := by
  unfold modelP entryP
  by_cases h : d < tE
  · simp [h]
  · simp [h]

/-- Value of a group: the bound at the envelope descriptors (0 if the group is not admissible). -/
def gvalTU (nE W2 QU QT D1 pen NT r1 k0 j t X : ℕ) (g : ℕ × ℕ) : ℕ :=
  if regTU t j g.1 g.2 && regTU t j (g.1 + 1) (g.2 + 1) && decide (g.2 < t ∨ t ≤ g.1) then
    entryP nE W2 QU QT D1 pen (decide (g.1 < t)) (envTU NT r1 k0 j t X g.1 g.2)
      (envTU NT r1 k0 j t X (g.1 + 1) (g.2 + 1))
  else 0

def gvalUU (nE W2 QU QT D1 pen NT r1 k0 j t Y : ℕ) (g : ℕ × ℕ) : ℕ :=
  if regUU t j k0 g.1 g.2 && regUU t j k0 (g.1 + 1) (g.2 + 1) &&
      decide (g.2 < uuE t ∨ uuE t ≤ g.1) then
    entryP nE W2 QU QT D1 pen (decide (g.1 < uuE t)) (envUU NT r1 k0 j t Y g.1 g.2)
      (envUU NT r1 k0 j t Y (g.1 + 1) (g.2 + 1))
  else 0

/-- Group size parameter. -/
def Gsz : ℕ := 8

def leafG (nL nH N W W2 QU QT : ℕ) (m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (nH + 3) / 6
  let nE := max nL (6 * r0 - 3)
  let NTL := (nE + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  let q0 := qv QU (k0 - 1)
  if sh = 0 then
    decide (1 ≤ j ∧ j ≤ m ∧ j ≤ k0 ∧ t + r1' ≤ NTL ∧ 1 + r1' ≤ lt1 nE W q0) &&
      (let gs := (groupsOf Gsz m t).map fun g =>
          (g.1, g.2, gvalTU nE W2 QU QT D1' (r1' + t) NTL r1' k0 j t (lt1 nE W q0 - 1 - r1') g)
       contig gs 0 m && goodWm m gs)
  else
    decide (2 ≤ j ∧ j ≤ m + 1 ∧ j ≤ k0 ∧ t + r1' ≤ NTL ∧ 2 + (N - lu1 nE W q0) ≤ k0) &&
      (let gs := (groupsOf Gsz m t).map fun g =>
          (g.1, g.2, gvalUU nE W2 QU QT D1' (r1' + t) NTL r1' k0 j t
            (k0 - 2 - (N - lu1 nE W q0)) g)
       contig gs 0 m && goodWm m gs)

/-- From group values to good bounds for the actual demand family. -/
theorem good_of_groups {m : ℕ} {X : ℕ → Finset ℕ} (gs : List (ℕ × ℕ × ℕ))
    (hc : contig gs 0 m = true) (hg : goodWm m gs = true)
    (hval : ∀ g ∈ gs, ∀ d, g.1 ≤ d → d ≤ g.2.1 → d < m → g.2.2 ≤ (X d).card) :
    HasGoodBounds m X := by
  refine ⟨fun d => (X d).card, fun d _ => le_rfl, goodList_of_groups_lt gs (fun d hd => ?_) hg⟩
  obtain ⟨g, hgm, h1, h2⟩ := contig_cover gs 0 m hc d (Nat.zero_le _) hd
  exact ⟨g, hgm, h1, h2, hval g hgm d h1 h2 hd⟩

theorem leafG_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnL : nL ≤ n) (hnH : n ≤ nH)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card)
    {m D0 D1 r0 r1 sh j : ℕ} (hD : D0 ≤ Dd n A ∧ Dd n A ≤ D1) (hr : r0 ≤ Rr n A ∧ Rr n A ≤ r1)
    (h : leafG nL nH uL.length W W2 QU QT m D0 D1 r0 r1 sh j = true) : Supplies A m := by
  have hv' := valid_filter hd.hv hnH
  set uL' := uL.filter fun x => decide (x ≤ n) with huL'
  set tL' := tL.filter fun x => decide (x ≤ n) with htL'
  have hsu : uL'.Sublist uL := List.filter_sublist
  have hst : tL'.Sublist tL := List.filter_sublist
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n) (uL := uL') (tL := tL')
  have hSle := S_length_le hv' (A := A)
  have hlen' : uL'.length ≤ uL.length := hsu.length_le
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hRleH : (n + 3) / 6 ≤ (nH + 3) / 6 := Nat.div_le_div_right (by omega)
  have hD' : Dd n A ≤ min D1 (uL.length - 1 - r0) := by omega
  have hr' : Rr n A ≤ min r1 ((nH + 3) / 6) := by omega
  have hk0 : D0 + r0 + 1 ≤ Dd n A + Rr n A + 1 := by omega
  have hnE : max nL (6 * r0 - 3) ≤ n := by omega
  have hNTL : (max nL (6 * r0 - 3) + 3) / 6 ≤ (n + 3) / 6 := Nat.div_le_div_right (by omega)
  have hex : ∃ x, x ∈ uL'.drop (D0 + r0 + 1 - 1) := by
    refine ⟨(uL'.drop (D0 + r0 + 1 - 1)).headD 0, ?_⟩
    have : 0 < (uL'.drop (D0 + r0 + 1 - 1)).length := by rw [List.length_drop]; omega
    cases hl : uL'.drop (D0 + r0 + 1 - 1) with
    | nil => rw [hl] at this; simp at this
    | cons y l => simp
  obtain ⟨x0, hx0⟩ := hex
  have hunit : ∀ x ∈ uL'.drop (D0 + r0 + 1 - 1), x ≠ 0 ∧ x ≤ n ∧ Nat.Coprime x 6 ∧
      (qv QU (D0 + r0 + 1 - 1) : ℚ) / 2 ^ 32 ≤ rho5 x := by
    intro x hx
    have hxn : x ∈ uns n := (hv'.2.2.1 x).1 (List.mem_of_mem_drop hx)
    simp only [uns, mem_filter, mem_Icc] at hxn
    exact ⟨by omega, hxn.1.2, cop6_of hxn.2, hd.hR.1 _ _ ((hsu.drop _).subset hx)⟩
  unfold leafG at h
  simp only at h
  split_ifs at h with hsh
  · rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨hj1, hjm, hjk, htN, hL⟩, hcg, hgw⟩ := h
    set nE := max nL (6 * r0 - 3)
    set L := lt1 nE W (qv QU (D0 + r0 + 1 - 1))
    have hLx : ∀ x ∈ uL'.drop (D0 + r0 + 1 - 1),
        L ≤ ((tts n).filter fun y => Nat.Coprime x y).card := by
      intro x hx
      obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
      rw [← tts_cop_eq]
      exact cntT1_ge hnE a1 a3 a4 (hd.hW x a1 (by omega))
    have hLN : L ≤ (n + 3) / 6 := by
      have := hLx x0 hx0
      rw [← card_tts]; exact this.trans (card_le_card (filter_subset _ _))
    obtain ⟨S, hSt, hrel⟩ := exists_TU hv' hA hcard (r1 := min r1 ((nH + 3) / 6))
      (X := L - 1 - min r1 ((nH + 3) / 6)) (NCT := (n + 3) / 6 - L)
      (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj1 (by omega) (by omega) hjk (by omega) (by omega)
      (fun x hx => by
        have := hc_add_cop (tts n) x
        have := hLx x hx
        have := card_tts n
        omega)
    refine Or.inl ⟨S, good_of_groups _ hcg hgw ?_⟩
    intro g hg d hd1 hd2 hdm
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at hd1 hd2 ⊢
    unfold gvalTU
    split_ifs with hreg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg
      obtain ⟨⟨hra, hrb⟩, hkind⟩ := hreg
      unfold TUStrategy.demands demandTU
      rw [hSt]
      have hb := block_card_le (m + 1 - j) S.τ
      have ea := envTU_le (NT := (max nL (6 * r0 - 3) + 3) / 6) (r1 := min r1 ((nH + 3) / 6))
        (k0 := D0 + r0 + 1) (X := L - 1 - min r1 ((nH + 3) / 6)) hra hd1 hd2
      have eb := envTU_le (NT := (max nL (6 * r0 - 3) + 3) / 6) (r1 := min r1 ((nH + 3) / 6))
        (k0 := D0 + r0 + 1) (X := L - 1 - min r1 ((nH + 3) / 6)) hrb (by omega : g'.1 + 1 ≤ d + 1)
        (by omega : d + 1 ≤ g'.2 + 1)
      have m0 := bmTU_mono (NT := (n + 3) / 6) (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1)
        (j := j) (t := m + 1 - j) (X := L - 1 - min r1 ((nH + 3) / 6)) (i := d) hNTL
      have m1 := bmTU_mono (NT := (n + 3) / 6) (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1)
        (j := j) (t := m + 1 - j) (X := L - 1 - min r1 ((nH + 3) / 6)) (i := d + 1) hNTL
      have r0' := relD_mono hsu hst (ea.1.trans m0.1) (ea.2.trans m0.2) (hrel d (by omega))
      have r1'' := relD_mono hsu hst (eb.1.trans m1.1) (eb.2.trans m1.2) (hrel (d + 1) (by omega))
      have key := modelP_le hd.hv hd.hR hd.hW2 hnE (bm := fun i => if i = d then
          envTU ((max nL (6 * r0 - 3) + 3) / 6) (min r1 ((nH + 3) / 6)) (D0 + r0 + 1) j (m + 1 - j)
            (L - 1 - min r1 ((nH + 3) / 6)) g'.1 g'.2
        else envTU ((max nL (6 * r0 - 3) + 3) / 6) (min r1 ((nH + 3) / 6)) (D0 + r0 + 1) j (m + 1 - j)
            (L - 1 - min r1 ((nH + 3) / 6)) (g'.1 + 1) (g'.2 + 1))
        (bTU (m + 1 - j) S.τ S.w) (m + 1 - j) (block (m + 1 - j) S.τ) hD'
        (show Rr n A + (block (m + 1 - j) S.τ).card ≤ min r1 ((nH + 3) / 6) + (m + 1 - j) by omega) d
        (by simpa using r0') (by simpa using r1'')
      rw [modelP_eq_entry] at key
      have hk : decide (d < m + 1 - j) = decide (g'.1 < m + 1 - j) := by
        simp only [decide_eq_decide]; omega
      simpa [hk, show d + 1 ≠ d by omega] using key
    · exact Nat.zero_le _
  · rw [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨⟨hj2, hjm, hjk, htN, hY⟩, hcg, hgw⟩ := h
    set nE := max nL (6 * r0 - 3)
    set LU := lu1 nE W (qv QU (D0 + r0 + 1 - 1))
    obtain ⟨S, hSt, hrel⟩ := exists_UU hv' hA hcard (r1 := min r1 ((nH + 3) / 6))
      (Y := D0 + r0 + 1 - 2 - (uL.length - LU)) (NCU := uL.length - LU)
      (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj2 (by omega) hjk (by omega) (by omega)
      (fun x hx => by
        obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
        have hc1 := cntU1_ge hnE a1 a4 (hd.hW x a1 (by omega)) (W := W)
        rw [uns_cop_eq] at hc1
        have hc2 := hc_add_cop (uns n) x
        have hc3 : ncU n x ≤ hc (uns n) x := hc_mono (erase_subset _ _) x
        have hc4 := card_uns_eq hv'
        omega)
    refine Or.inr ⟨S, good_of_groups _ hcg hgw ?_⟩
    intro g hg d hd1 hd2 hdm
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 hg
    simp only at hd1 hd2 ⊢
    unfold gvalUU
    split_ifs with hreg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg
      obtain ⟨⟨hra, hrb⟩, hkind⟩ := hreg
      unfold UUStrategy.demands demandUU
      rw [hSt]
      have hb := block_card_le (m + 1 - j) S.τ
      have ea := envUU_le (NT := (max nL (6 * r0 - 3) + 3) / 6) (r1 := min r1 ((nH + 3) / 6))
        (Y := D0 + r0 + 1 - 2 - (uL.length - LU)) hra hd1 hd2
      have eb := envUU_le (NT := (max nL (6 * r0 - 3) + 3) / 6) (r1 := min r1 ((nH + 3) / 6))
        (Y := D0 + r0 + 1 - 2 - (uL.length - LU)) hrb (by omega : g'.1 + 1 ≤ d + 1)
        (by omega : d + 1 ≤ g'.2 + 1)
      have m0 := bmUU_mono (NT := (n + 3) / 6) (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1)
        (j := j) (t := m + 1 - j) (Y := D0 + r0 + 1 - 2 - (uL.length - LU)) (i := d) hNTL
      have m1 := bmUU_mono (NT := (n + 3) / 6) (r1 := min r1 ((nH + 3) / 6)) (k0 := D0 + r0 + 1)
        (j := j) (t := m + 1 - j) (Y := D0 + r0 + 1 - 2 - (uL.length - LU)) (i := d + 1) hNTL
      have r0' := relD_mono hsu hst (ea.1.trans m0.1) (ea.2.trans m0.2) (hrel d (by omega))
      have r1'' := relD_mono hsu hst (eb.1.trans m1.1) (eb.2.trans m1.2) (hrel (d + 1) (by omega))
      have key := modelP_le hd.hv hd.hR hd.hW2 hnE (bm := fun i => if i = d then
          envUU ((max nL (6 * r0 - 3) + 3) / 6) (min r1 ((nH + 3) / 6)) (D0 + r0 + 1) j (m + 1 - j)
            (D0 + r0 + 1 - 2 - (uL.length - LU)) g'.1 g'.2
        else envUU ((max nL (6 * r0 - 3) + 3) / 6) (min r1 ((nH + 3) / 6)) (D0 + r0 + 1) j (m + 1 - j)
            (D0 + r0 + 1 - 2 - (uL.length - LU)) (g'.1 + 1) (g'.2 + 1))
        (bUU (m + 1 - j) S.u' S.τ S.w) (uuE (m + 1 - j)) (block (m + 1 - j) S.τ) hD'
        (show Rr n A + (block (m + 1 - j) S.τ).card ≤ min r1 ((nH + 3) / 6) + (m + 1 - j) by omega) d
        (by simpa using r0') (by simpa using r1'')
      rw [modelP_eq_entry] at key
      have hk : decide (d < uuE (m + 1 - j)) = decide (g'.1 < uuE (m + 1 - j)) := by
        simp only [decide_eq_decide]; omega
      simpa [hk, show d + 1 ≠ d by omega] using key
    · exact Nat.zero_le _

/-! ## Trees with grouped leaves -/

def chkTG (nL nH N W W2 QU QT : ℕ) (m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (nH + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | sh :: j :: rest' => if leafG nL nH N W W2 QU QT m D0 D1 r0 r1 sh j then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkTG nL nH N W W2 QU QT m fuel D0 mid r0 r1 rest' with
        | some rest'' => chkTG nL nH N W W2 QU QT m fuel (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkTG nL nH N W W2 QU QT m fuel D0 D1 r0 mid rest' with
        | some rest'' => chkTG nL nH N W W2 QU QT m fuel D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else none

theorem chkTG_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnL : nL ≤ n) (hnH : n ≤ nH)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card) (m : ℕ) :
    ∀ (fuel D0 D1 r0 r1 : ℕ) (l rest : List ℕ),
      chkTG nL nH uL.length W W2 QU QT m fuel D0 D1 r0 r1 l = some rest →
      D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m := by
  intro fuel
  induction fuel with
  | zero => intro D0 D1 r0 r1 l rest h; simp [chkTG] at h
  | succ fuel ih =>
    intro D0 D1 r0 r1 l rest h hD0 hD1 hr0 hr1
    cases l with
    | nil => simp [chkTG] at h
    | cons c rest0 =>
      simp only [chkTG] at h
      split_ifs at h with h0 h0' h1 h2 h3
      · exfalso
        have hv' := valid_filter hd.hv hnH
        have hkc := key_count hA hcard
        have hSlen := S_length hv' hA (n := n)
        have hSle := S_length_le hv' (A := A)
        have hlen' : (uL.filter fun x => decide (x ≤ n)).length ≤ uL.length :=
          List.filter_sublist.length_le
        have hRle : Rr n A ≤ (n + 3) / 6 := by
          rw [← card_tts]; exact card_le_card sdiff_subset
        have hRleH : (n + 3) / 6 ≤ (nH + 3) / 6 := Nat.div_le_div_right (by omega)
        omega
      · split at h
        · split_ifs at h with hl
          exact leafG_sound hd hnL hnH hA hcard ⟨hD0, hD1⟩ ⟨hr0, hr1⟩ hl
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Dd n A ≤ mid
            · exact ih _ _ _ _ _ _ hl hD0 hc hr0 hr1
            · exact ih _ _ _ _ _ _ h (by omega) hD1 hr0 hr1
          · simp at h
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Rr n A ≤ mid
            · exact ih _ _ _ _ _ _ hl hD0 hD1 hr0 hc
            · exact ih _ _ _ _ _ _ h hD0 hD1 (by omega) hr1
          · simp at h
        · simp at h

def chkBoxG (nL nH : ℕ) (C : CertP) (m D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkTG (max nL (6 * m)) nH C.uL.length C.W C.W2 C.QU C.QT m (l.length + 1) D0 D1 r0 r1 l).isSome

theorem boxOK_of_chkG {nL nH : ℕ} {C : CertP} (hb : baseP nH C = true) {m D0 D1 r0 r1 : ℕ}
    {l : List ℕ} (h : chkBoxG nL nH C m D0 D1 r0 r1 l = true) : BoxOK nL nH m D0 D1 r0 r1 := by
  intro n hnL hnH hm6 A hA hcard h1 h2 h3 h4
  simp only [chkBoxG, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkTG_sound (dataOK_of_baseP hb) (show max nL (6 * m) ≤ n by omega) hnH hA hcard m
    _ _ _ _ _ _ _ hrest h1 h2 h3 h4

end CnP
end Erdos883
