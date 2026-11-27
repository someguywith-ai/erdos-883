import Erdos883.MidSpec
import Erdos883.CnP2Base
import Erdos883.CnP2Fast

/-!
# Mid range: the two-sided model from kernel-checked tables is valid (F1)

M1's Lemma "validity of the interval model", in the lower-bound form used by the certificates.
The order statistics are read from packed 40-bit fixed-point tables (`2^32 ρ`, rounded down), as
produced and kernel-checked by L13's chunked base machinery (`CnP2Base.PrefE`): for a class `pr`
and `N`, a list `L` of exactly the class elements of `[1, N]` with `tabV Q i ≤ ρ(L[i])` and `Q`
nondecreasing (`TabOK`).

* `tabOK_of_pref`  : `PrefE` chunk chain + count ⇒ `TabOK`.
* `tsQ_count`      : (a) of `ModelValid` for `tsQ` (bottom bound from `N₂`, top bound from `N₁`).
* `tsF_count`      : (b) of `ModelValid` for `tsF`.
* `tsQ_mono`       : monotonicity.
* **`twoSided_valid`** : `ModelValid I (twoSided I (tabOS …) …)`.

The masses are read by a binary search whose result is *verified* (`tabCnt`): no correctness
proof of the search is needed.
-/

namespace Erdos883.Mid

open Finset Erdos883.Sieve Erdos883.Cn Erdos883.CnP Erdos883.CnP2

/-! ## Tables -/

/-- Entry `i` of a packed 40-bit table, divided by `2^32`. -/
def tabV (Q i : ℕ) : ℚ := (qvS Q i : ℚ) / 4294967296

lemma tabV_eq (Q i : ℕ) : tabV Q i = (qv Q i : ℚ) / 2 ^ 32 := by
  unfold tabV; rw [qvS_eq]; norm_num

lemma tabV_nonneg (Q i : ℕ) : 0 ≤ tabV Q i := by unfold tabV; positivity

/-- Binary search for the first entry `≥ y` in `[lo, hi)` (fuel `f`). -/
def bsr (Q : ℕ) (y : ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | f + 1, lo, hi =>
    if lo < hi then
      (if y ≤ tabV Q ((lo + hi) / 2) then bsr Q y f lo ((lo + hi) / 2)
       else bsr Q y f ((lo + hi) / 2 + 1) hi)
    else hi

/-- Number of entries `< y` (an upper bound in general, exact for a nondecreasing table): the
search result `h` is accepted only if `y ≤ tabV Q h`. -/
def tabCnt (Q len : ℕ) (y : ℚ) : ℕ :=
  let h := bsr Q y 64 0 len
  if h < len ∧ y ≤ tabV Q h then h else len

/-- Order statistics of a table of length `len`. -/
def tabOS (Q len : ℕ) : OrdStat := ⟨len, tabV Q, tabCnt Q len⟩

/-- The class elements of `[1, n]`. -/
def clsF (pr : ℕ → Bool) (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun x => pr x = true)

/-- **Table data** for class `pr` at `N`: a list of exactly the class elements of `[1, N]`, the
table entries are lower bounds of their `ρ`, and the table is nondecreasing. -/
def TabOK (N : ℕ) (pr : ℕ → Bool) (Q len : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = len ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ clsF pr N) ∧
    (∀ i, i < len → tabV Q i ≤ rho5 (L.getD i 0)) ∧
    (∀ i, i + 1 < len → tabV Q i ≤ tabV Q (i + 1))

theorem tabOK_of_pref {N len Q acc : ℕ} {pr : ℕ → Bool} (h : PrefE N pr Q len acc)
    (hc : (clsF pr N).card ≤ len) : TabOK N pr Q len := by
  obtain ⟨L, hL, hP⟩ := h
  refine ⟨L, hL, hP.nd, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · refine mem_iff_of_count hP.nd (fun x hx => ?_) (by rw [hL]; exact hc)
    obtain ⟨a1, a2, a3⟩ := hP.mem x hx
    simp only [clsF, mem_filter, mem_Icc]; exact ⟨⟨a1, a2⟩, a3⟩
  · rw [tabV_eq]; exact hP.rho i (by omega)
  · rw [tabV_eq, tabV_eq]
    have := hP.mono i (by omega)
    have : (qv Q i : ℚ) ≤ qv Q (i + 1) := by exact_mod_cast this
    gcongr

section Tab
variable {N len Q : ℕ} {pr : ℕ → Bool}

theorem TabOK.mono (h : TabOK N pr Q len) {i j : ℕ} (hij : i ≤ j) (hj : j < len) :
    tabV Q i ≤ tabV Q j := by
  obtain ⟨L, -, -, -, -, hm⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega) (by omega)).trans (hm (i + k) (by omega))

theorem TabOK.card (h : TabOK N pr Q len) : (clsF pr N).card = len := by
  obtain ⟨L, hL, hnd, hmem, -, -⟩ := h
  have : clsF pr N = L.toFinset := by ext x; rw [List.mem_toFinset, hmem]
  rw [this, List.toFinset_card_of_nodup hnd, hL]

lemma clsF_mono {pr : ℕ → Bool} {n n' : ℕ} (h : n ≤ n') : clsF pr n ⊆ clsF pr n' := by
  intro x hx
  simp only [clsF, mem_filter, mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

/-- The set counted in `ModelValid` (with `pr` for the class). -/
def belowF (pr : ℕ → Bool) (n : ℕ) (y : ℚ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => pr x = true ∧ rho5 x < y)

lemma belowF_sub (pr : ℕ → Bool) (n : ℕ) (y : ℚ) : belowF pr n y ⊆ clsF pr n := by
  intro x hx; simp only [belowF, clsF, mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩

/-- (L1) Bottom bound: at most `a` class elements of `[1, n]`, `n ≤ N`, are below entry `a`. -/
theorem TabOK.below_le (h : TabOK N pr Q len) {n a : ℕ} (hn : n ≤ N) (ha : a < len) {y : ℚ}
    (hy : y ≤ tabV Q a) : (belowF pr n y).card ≤ a := by
  obtain ⟨L, hL, hnd, hmem, hrho, hm⟩ := h
  have hmono : ∀ i j, i ≤ j → j < len → tabV Q i ≤ tabV Q j :=
    fun i j hij hj => TabOK.mono ⟨L, hL, hnd, hmem, hrho, hm⟩ hij hj
  have hsub : belowF pr n y ⊆ (L.take a).toFinset := by
    intro x hx
    simp only [belowF, mem_filter, mem_Icc] at hx
    have hxL : x ∈ L := (hmem x).2 (by
      simp only [clsF, mem_filter, mem_Icc]; exact ⟨⟨hx.1.1, hx.1.2.trans hn⟩, hx.2.1⟩)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hxL
    rw [List.mem_toFinset]
    by_cases hia : a ≤ i
    · exfalso
      have h1 := hrho i (by omega)
      rw [List.getD_eq_getElem _ _ hi] at h1
      have h2 := hmono a i hia (by omega)
      linarith [hx.2.2]
    · push Not at hia
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp; omega, ?_⟩
      simp
  calc (belowF pr n y).card ≤ (L.take a).toFinset.card := card_le_card hsub
    _ ≤ (L.take a).length := List.toFinset_card_le _
    _ ≤ a := by simp

/-- (L2) Top bound: for `n ≥ N`, the class elements of `[1, n]` below `y` number at most those
of `[1, N]` plus the new class elements. -/
theorem TabOK.below_top (h : TabOK N pr Q len) {n : ℕ} (hn : N ≤ n) (y : ℚ) :
    (belowF pr n y).card ≤ (belowF pr N y).card + ((clsF pr n).card - len) := by
  have hc := h.card
  have hsplit := card_filter_add_card_filter_not (s := belowF pr n y) (fun x => x ≤ N)
  have h1 : (belowF pr n y).filter (fun x => x ≤ N) ⊆ belowF pr N y := by
    intro x hx
    simp only [belowF, mem_filter, mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1.1, hx.2⟩, hx.1.2⟩
  have h2 : (belowF pr n y).filter (fun x => ¬ x ≤ N) ⊆ clsF pr n \ clsF pr N := by
    intro x hx
    simp only [belowF, clsF, mem_filter, mem_Icc, mem_sdiff] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.1⟩, fun h' => hx.2 h'.1.2⟩
  have h3 := card_le_card h2
  rw [card_sdiff_of_subset (clsF_mono hn), hc] at h3
  have := card_le_card h1
  omega

/-- (L3) Mass bound: class elements of `[1, n]`, `n ≤ N`, below `y` are at most the table entries
below `y`. -/
theorem TabOK.below_tab (h : TabOK N pr Q len) {n : ℕ} (hn : n ≤ N) (y : ℚ) :
    (belowF pr n y).card ≤ ((range len).filter (fun i => tabV Q i < y)).card := by
  obtain ⟨L, hL, hnd, hmem, hrho, hm⟩ := h
  have hsub : belowF pr n y ⊆ ((range len).filter (fun i => tabV Q i < y)).image
      (fun i => L.getD i 0) := by
    intro x hx
    simp only [belowF, mem_filter, mem_Icc] at hx
    have hxL : x ∈ L := (hmem x).2 (by
      simp only [clsF, mem_filter, mem_Icc]; exact ⟨⟨hx.1.1, hx.1.2.trans hn⟩, hx.2.1⟩)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hxL
    rw [mem_image]
    refine ⟨i, ?_, by rw [List.getD_eq_getElem _ _ hi]⟩
    simp only [mem_filter, mem_range]
    have h1 := hrho i (by omega)
    rw [List.getD_eq_getElem _ _ hi] at h1
    exact ⟨by omega, lt_of_le_of_lt h1 hx.2.2⟩
  exact (card_le_card hsub).trans card_image_le

theorem TabOK.tab_le_cnt (h : TabOK N pr Q len) (y : ℚ) :
    ((range len).filter (fun i => tabV Q i < y)).card ≤ tabCnt Q len y := by
  unfold tabCnt
  simp only []
  split_ifs with hh
  · have hsub : (range len).filter (fun i => tabV Q i < y) ⊆ range (bsr Q y 64 0 len) := by
      intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      by_contra hc
      push Not at hc
      have := h.mono hc hi.1
      linarith [hh.2, hi.2]
    exact (card_le_card hsub).trans (by simp)
  · exact (card_le_card (filter_subset _ _)).trans (by simp)

end Tab

/-! ## Floor/ceil facts -/

lemma rfloor_le (x : ℚ) : ((Rat.floor x : ℤ) : ℚ) ≤ x := Rat.floor_le x

lemma lt_rfloor_add_one (x : ℚ) : x < ((Rat.floor x : ℤ) : ℚ) + 1 := by
  have := Rat.lt_floor_add_one x; push_cast at this; exact this

lemma rfloor_mono {x y : ℚ} (h : x ≤ y) : Rat.floor x ≤ Rat.floor y := Rat.floor_monotone h

/-! ## Validity of `tsQ` -/

section Valid
variable (I : Iv) (pr : ℕ → Bool) (c θ : ℚ) (Q1 len1 Q2 len2 : ℕ)

/-- Hypotheses on one class. -/
structure ClsHyp : Prop where
  t1 : TabOK I.N1 pr Q1 len1
  t2 : TabOK I.N2 pr Q2 len2
  l1 : 1 ≤ len1
  l2 : 1 ≤ len2
  N1pos : 0 < I.N1
  N12 : I.N1 ≤ I.N2
  cls : ∀ n, ((clsF pr n).card : ℚ) ≤ c * ((n : ℚ) / 6) + θ
  cross : tabV Q2 0 ≤ tabV Q1 0

variable {I pr c θ Q1 len1 Q2 len2}

lemma q_facts (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) {n : ℕ} (hn : InIv I n) :
    0 < I.q1 ∧ I.q1 ≤ (n : ℚ) / 6 ∧ (n : ℚ) / 6 ≤ I.q2 := by
  obtain ⟨h1, h2⟩ := hn
  have a : (0 : ℚ) < I.N1 := by exact_mod_cast hH.N1pos
  have b : (I.N1 : ℚ) ≤ n := by exact_mod_cast h1
  have d : (n : ℚ) ≤ I.N2 := by exact_mod_cast h2
  unfold Iv.q1 Iv.q2
  refine ⟨by positivity, by linarith, by linarith⟩

/-- Bottom part `B(s)` of `tsQ`. -/
def bPart (q1 : ℚ) (d2 : OrdStat) (s : ℚ) : ℚ :=
  if s ≤ 0 then d2.v 0 else d2.v ((min (max (-Rat.floor (-(s * q1))) 1) (d2.len : ℤ)).toNat - 1)

/-- Top part `T(s)` of `tsQ`, as a function of `i_max`. -/
def tPart (d1 d2 : OrdStat) (imax : ℤ) : ℚ :=
  if imax ≤ 0 then d1.v (d1.len - 1) else
    let idx : ℤ := (d1.len : ℤ) + 1 - imax
    if 1 ≤ idx then d1.v (idx.toNat - 1) else d2.v 0

def imaxOf (c θ q1 q2 s : ℚ) : ℤ := Rat.floor ((c - s) * (if s ≤ c then q2 else q1) + 1 + θ)

lemma tsQ_eq (c θ q1 q2 : ℚ) (d1 d2 : OrdStat) (s : ℚ) :
    tsQ c θ q1 q2 d1 d2 s = max (bPart q1 d2 s) (tPart d1 d2 (imaxOf c θ q1 q2 s)) := rfl

lemma belowF_max (pr : ℕ → Bool) (n : ℕ) (a b : ℚ) :
    (belowF pr n (max a b)).card = max (belowF pr n a).card (belowF pr n b).card := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    have : belowF pr n a ⊆ belowF pr n b := by
      intro x hx; simp only [belowF, mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 h⟩
    rw [max_eq_right (card_le_card this)]
  · rw [max_eq_left h]
    have : belowF pr n b ⊆ belowF pr n a := by
      intro x hx; simp only [belowF, mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2 h⟩
    rw [max_eq_left (card_le_card this)]

theorem bPart_count (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) {n : ℕ} (hn : InIv I n) (s : ℚ) :
    ((belowF pr n (bPart I.q1 (tabOS Q2 len2) s)).card : ℚ) < max 1 (s * ((n : ℚ) / 6)) := by
  obtain ⟨hq1, hq1n, -⟩ := q_facts hH hn
  unfold bPart
  split_ifs with hs
  · have := hH.t2.below_le hn.2 (a := 0) (by have := hH.l2; omega) (le_refl _)
    have : ((belowF pr n ((tabOS Q2 len2).v 0)).card : ℚ) = 0 := by
      simp only [tabOS] at this ⊢; exact_mod_cast (by omega : (belowF pr n (tabV Q2 0)).card = 0)
    rw [this]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · push Not at hs
    set z := s * I.q1 with hz
    set R : ℤ := min (max (-Rat.floor (-z)) 1) (len2 : ℤ) with hR
    have hR1 : 1 ≤ R := by
      have := hH.l2
      rw [hR]; apply le_min (le_max_right _ _); exact_mod_cast this
    have hR2 : R ≤ len2 := min_le_right _ _
    have hb := hH.t2.below_le hn.2 (a := R.toNat - 1) (by omega) (le_refl _)
    simp only [tabOS]
    have hc : ((belowF pr n (tabV Q2 (R.toNat - 1))).card : ℚ) ≤ ((R.toNat - 1 : ℕ) : ℚ) := by
      exact_mod_cast hb
    refine lt_of_le_of_lt hc ?_
    rcases eq_or_lt_of_le hR1 with h1 | h1
    · have : R.toNat - 1 = 0 := by omega
      rw [this]; simp only [Nat.cast_zero]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    · -- `R ≤ ⌈z⌉`, so `R - 1 < z ≤ s q`
      have hRc : R ≤ -Rat.floor (-z) := by
        rw [hR]
        refine (min_le_left _ _).trans ?_
        exact max_le le_rfl (by omega)
      have hf := lt_rfloor_add_one (-z)
      have hcast : ((R.toNat - 1 : ℕ) : ℚ) = (R : ℚ) - 1 := by
        have : ((R.toNat - 1 : ℕ) : ℤ) = R - 1 := by omega
        rw [show ((R.toNat - 1 : ℕ) : ℚ) = (((R.toNat - 1 : ℕ) : ℤ) : ℚ) by norm_cast, this]
        push_cast; ring
      rw [hcast]
      have hRq : (R : ℚ) ≤ -((Rat.floor (-z) : ℤ) : ℚ) := by exact_mod_cast hRc
      have : s * I.q1 ≤ s * ((n : ℚ) / 6) := mul_le_mul_of_nonneg_left hq1n hs.le
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      linarith

theorem tPart_count (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) {n : ℕ} (hn : InIv I n) (s : ℚ) :
    ((belowF pr n (tPart (tabOS Q1 len1) (tabOS Q2 len2) (imaxOf c θ I.q1 I.q2 s))).card : ℚ) <
      max 1 (s * ((n : ℚ) / 6)) := by
  obtain ⟨hq1, hq1n, hqn2⟩ := q_facts hH hn
  set q : ℚ := (n : ℚ) / 6 with hq
  set K := (clsF pr n).card with hK
  have hKc : (K : ℚ) ≤ c * q + θ := hH.cls n
  -- `(c - s) q̄ ≥ (c - s) q`
  have hbar : (c - s) * q ≤ (c - s) * (if s ≤ c then I.q2 else I.q1) := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hqn2 (by linarith)
    · exact mul_le_mul_of_nonpos_left hq1n (by linarith)
  set z := (c - s) * (if s ≤ c then I.q2 else I.q1) + 1 + θ with hz
  have himax : imaxOf c θ I.q1 I.q2 s = Rat.floor z := rfl
  have hsub := card_le_card (belowF_sub pr n (tPart (tabOS Q1 len1) (tabOS Q2 len2) (imaxOf c θ I.q1 I.q2 s)))
  rw [← hK] at hsub
  change ((belowF pr n (if imaxOf c θ I.q1 I.q2 s ≤ 0 then tabV Q1 (len1 - 1) else
    if 1 ≤ (len1 : ℤ) + 1 - imaxOf c θ I.q1 I.q2 s then
      tabV Q1 (((len1 : ℤ) + 1 - imaxOf c θ I.q1 I.q2 s).toNat - 1) else tabV Q2 0)).card : ℚ) < _
  change _ ≤ K at hsub
  split_ifs at hsub ⊢ with h1 h2
  · -- `i_max ≤ 0`: no rank `≥ s q` exists; the count is at most `K < s q`
    rw [himax] at h1
    have : z < 1 := by
      have := rfloor_le z
      by_contra hc; push Not at hc
      have : (1 : ℤ) ≤ Rat.floor z := Rat.le_floor_iff.2 (by exact_mod_cast hc)
      omega
    have hKs : (K : ℚ) < s * q := by linarith
    have : ((belowF pr n (tabV Q1 (len1 - 1))).card : ℚ) ≤ K := by
      exact_mod_cast card_le_card (belowF_sub pr n _)
    exact lt_of_lt_of_le (lt_of_le_of_lt this hKs) (le_max_right _ _)
  · -- top bound from `N₁`
    rw [himax] at h1 h2
    set im := Rat.floor z with him
    have hN1n := hn.1
    have htop := hH.t1.below_top hN1n (tabV Q1 ((↑len1 + 1 - im).toNat - 1))
    have hlow := hH.t1.below_le (n := I.N1) le_rfl (a := (↑len1 + 1 - im).toNat - 1) (by omega)
      (le_refl _)
    have hKl : len1 ≤ K := by
      rw [hK, ← hH.t1.card]; exact card_le_card (clsF_mono hN1n)
    have hcnt : ((belowF pr n (tabV Q1 ((↑len1 + 1 - im).toNat - 1))).card : ℚ) ≤ (K : ℚ) - im := by
      have : ((belowF pr n (tabV Q1 ((↑len1 + 1 - im).toNat - 1))).card : ℤ) ≤ (K : ℤ) - im := by
        omega
      exact_mod_cast this
    have hf := lt_rfloor_add_one z
    refine lt_of_le_of_lt hcnt (lt_of_lt_of_le ?_ (le_max_right _ _))
    linarith
  · have := hH.t2.below_le hn.2 (a := 0) (by have := hH.l2; omega) (le_refl _)
    have : ((belowF pr n (tabV Q2 0)).card : ℚ) = 0 := by exact_mod_cast (by omega : (belowF pr n (tabV Q2 0)).card = 0)
    rw [this]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem tsQ_count (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) {n : ℕ} (hn : InIv I n) (s : ℚ) :
    ((belowF pr n (tsQ c θ I.q1 I.q2 (tabOS Q1 len1) (tabOS Q2 len2) s)).card : ℚ) <
      max 1 (s * ((n : ℚ) / 6)) := by
  rw [tsQ_eq, belowF_max]
  push_cast
  rcases le_total ((belowF pr n (bPart I.q1 (tabOS Q2 len2) s)).card)
    ((belowF pr n (tPart (tabOS Q1 len1) (tabOS Q2 len2) (imaxOf c θ I.q1 I.q2 s))).card) with h | h
  · rw [max_eq_right (by exact_mod_cast h)]; exact tPart_count hH hn s
  · rw [max_eq_left (by exact_mod_cast h)]; exact bPart_count hH hn s

theorem tsF_count (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) {n : ℕ} (hn : InIv I n) (y : ℚ) :
    ((belowF pr n y).card : ℚ) ≤ (n : ℚ) / 6 * tsF I.q1 (tabOS Q1 len1) (tabOS Q2 len2) y := by
  obtain ⟨hq1, hq1n, -⟩ := q_facts hH hn
  have a2 := (hH.t2.below_tab hn.2 y).trans (hH.t2.tab_le_cnt y)
  have htop := hH.t1.below_top hn.1 y
  have a1 := (hH.t1.below_tab (n := I.N1) le_rfl y).trans (hH.t1.tab_le_cnt y)
  have hK2 : (clsF pr n).card ≤ len2 := by
    rw [← hH.t2.card]; exact card_le_card (clsF_mono hn.2)
  have hmin : (belowF pr n y).card ≤ min (tabCnt Q2 len2 y) (tabCnt Q1 len1 y + (len2 - len1)) :=
    le_min a2 (by omega)
  unfold tsF
  simp only [tabOS]
  set m0 := min (tabCnt Q2 len2 y) (tabCnt Q1 len1 y + (len2 - len1))
  have hm0 : ((belowF pr n y).card : ℚ) ≤ m0 := by exact_mod_cast hmin
  have hm0' : (0 : ℚ) ≤ m0 := by positivity
  calc ((belowF pr n y).card : ℚ) ≤ m0 := hm0
    _ = I.q1 * ((m0 : ℚ) / I.q1) := by field_simp
    _ ≤ (n : ℚ) / 6 * ((m0 : ℚ) / I.q1) := by
        apply mul_le_mul_of_nonneg_right hq1n; positivity

/-! ## Monotonicity -/

theorem bPart_mono (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) :
    Monotone (bPart I.q1 (tabOS Q2 len2)) := by
  intro s s' hss
  unfold bPart
  simp only [tabOS]
  have hl2 := hH.l2
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact hH.t2.mono (Nat.zero_le _) (by omega)
  · exact absurd (lt_of_lt_of_le (not_le.1 h1) hss) (not_lt.2 h2)
  · apply hH.t2.mono _ (by omega)
    have : -Rat.floor (-(s * I.q1)) ≤ -Rat.floor (-(s' * I.q1)) := by
      have := rfloor_mono (x := -(s' * I.q1)) (y := -(s * I.q1)) (by
        have := (q_facts hH (n := I.N1) ⟨le_rfl, hH.N12⟩).1
        nlinarith)
      omega
    have : min (max (-Rat.floor (-(s * I.q1))) 1) (len2 : ℤ) ≤
        min (max (-Rat.floor (-(s' * I.q1))) 1) (len2 : ℤ) :=
      min_le_min_right _ (max_le_max_right _ this)
    omega

theorem imaxOf_anti (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) {s s' : ℚ} (hss : s ≤ s') :
    imaxOf c θ I.q1 I.q2 s' ≤ imaxOf c θ I.q1 I.q2 s := by
  unfold imaxOf
  apply rfloor_mono
  obtain ⟨hq1, -, -⟩ := q_facts hH (n := I.N1) ⟨le_rfl, hH.N12⟩
  have hq12 : I.q1 ≤ I.q2 := by
    unfold Iv.q1 Iv.q2; have : (I.N1 : ℚ) ≤ I.N2 := by exact_mod_cast hH.N12
    linarith
  rcases le_or_gt s' c with h2 | h2
  · rw [if_pos h2, if_pos (hss.trans h2)]; nlinarith
  · rw [if_neg (not_le.2 h2)]
    rcases le_or_gt s c with h1 | h1
    · rw [if_pos h1]; nlinarith
    · rw [if_neg (not_le.2 h1)]; nlinarith

/-- `tPart` on tables, in closed form. -/
lemma tPart_tab (i : ℤ) : tPart (tabOS Q1 len1) (tabOS Q2 len2) i =
    if i ≤ 0 then tabV Q1 (len1 - 1) else
      if 1 ≤ (len1 : ℤ) + 1 - i then tabV Q1 (((len1 : ℤ) + 1 - i).toNat - 1) else tabV Q2 0 := rfl

theorem tPart_anti (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) {i i' : ℤ} (hii : i' ≤ i) :
    tPart (tabOS Q1 len1) (tabOS Q2 len2) i ≤ tPart (tabOS Q1 len1) (tabOS Q2 len2) i' := by
  rw [tPart_tab, tPart_tab]
  have hl1 := hH.l1
  have hx : ∀ j, j < len1 → tabV Q2 0 ≤ tabV Q1 j := fun j hj =>
    hH.cross.trans (hH.t1.mono (Nat.zero_le _) hj)
  by_cases a1 : i ≤ 0
  · rw [if_pos a1, if_pos (hii.trans a1)]
  · rw [if_neg a1]
    by_cases a2 : 1 ≤ (len1 : ℤ) + 1 - i
    · rw [if_pos a2]
      by_cases b1 : i' ≤ 0
      · rw [if_pos b1]; exact hH.t1.mono (by omega) (by omega)
      · rw [if_neg b1, if_pos (by omega)]; exact hH.t1.mono (by omega) (by omega)
    · rw [if_neg a2]
      by_cases b1 : i' ≤ 0
      · rw [if_pos b1]; exact hx _ (by omega)
      · rw [if_neg b1]
        split_ifs
        · exact hx _ (by omega)
        · exact le_rfl

theorem tsQ_mono (hH : ClsHyp I pr c θ Q1 len1 Q2 len2) :
    Monotone (tsQ c θ I.q1 I.q2 (tabOS Q1 len1) (tabOS Q2 len2)) := by
  intro s s' hss
  rw [tsQ_eq, tsQ_eq]
  exact max_le_max (bPart_mono hH hss) (tPart_anti hH (imaxOf_anti hH hss))

theorem tsQ_nonneg (s : ℚ) : 0 ≤ tsQ c θ I.q1 I.q2 (tabOS Q1 len1) (tabOS Q2 len2) s := by
  rw [tsQ_eq]
  refine le_max_of_le_left ?_
  unfold bPart; simp only [tabOS]; split_ifs <;> exact tabV_nonneg _ _

end Valid

/-! ## Class sizes -/

lemma clsF_pU (n : ℕ) : clsF pU n = uns n := by
  ext x; simp [clsF, uns, pU, Bool.or_eq_true, beq_iff_eq]

lemma clsF_pT (n : ℕ) : clsF pT n = tts n := by
  ext x; simp [clsF, tts, pT, beq_iff_eq]

lemma cls_U (n : ℕ) : ((clsF pU n).card : ℚ) ≤ 2 * ((n : ℚ) / 6) + 2 / 3 := by
  rw [clsF_pU, card_uns]
  have : 3 * cntU n ≤ n + 2 := by unfold cntU; omega
  have : (3 * cntU n : ℚ) ≤ n + 2 := by exact_mod_cast this
  linarith

lemma cls_T (n : ℕ) : ((clsF pT n).card : ℚ) ≤ 1 * ((n : ℚ) / 6) + 1 / 2 := by
  rw [clsF_pT, card_tts]
  have : 6 * ((n + 3) / 6) ≤ n + 3 := Nat.mul_div_le _ _
  have : (6 * ((n + 3) / 6 : ℕ) : ℚ) ≤ n + 3 := by exact_mod_cast this
  linarith

lemma belowF_U (n : ℕ) (y : ℚ) :
    #{x ∈ Icc 1 n | Uc x ∧ rho5 x < y} = (belowF pU n y).card := by
  unfold belowF; congr 1

lemma belowF_T (n : ℕ) (y : ℚ) :
    #{x ∈ Icc 1 n | Tc x ∧ rho5 x < y} = (belowF pT n y).card := by
  unfold belowF; congr 1

/-! ## The model is valid -/

/-- **Validity of the two-sided table model** (M1's Lemma "validity of the interval model",
lower-bound tables). -/
theorem twoSided_valid (I : Iv) {QU1 lU1 QU2 lU2 QT1 lT1 QT2 lT2 : ℕ}
    (hU : ClsHyp I pU 2 (2 / 3) QU1 lU1 QU2 lU2) (hT : ClsHyp I pT 1 (1 / 2) QT1 lT1 QT2 lT2) :
    ModelValid I (twoSided I (tabOS QU1 lU1) (tabOS QU2 lU2) (tabOS QT1 lT1) (tabOS QT2 lT2)) := by
  refine ⟨tsQ_nonneg, tsQ_mono hU, tsQ_nonneg, tsQ_mono hT, fun n hn => ⟨fun s => ?_, fun s => ?_,
    fun y => ?_, fun y => ?_⟩⟩
  · rw [belowF_U]; exact tsQ_count hU hn s
  · rw [belowF_T]; exact tsQ_count hT hn s
  · rw [belowF_U]; exact tsF_count hU hn y
  · rw [belowF_T]; exact tsF_count hT hn y

/-- `ClsHyp` from the kernel-checked chunk chains (`PrefE`) at `N₁` and `N₂`. -/
theorem clsHyp_U {I : Iv} {QU1 lU1 QU2 lU2 a1 a2 : ℕ} (h1 : PrefE I.N1 pU QU1 lU1 a1)
    (h2 : PrefE I.N2 pU QU2 lU2 a2) (hc1 : cntU I.N1 ≤ lU1) (hc2 : cntU I.N2 ≤ lU2)
    (hl1 : 1 ≤ lU1) (hl2 : 1 ≤ lU2) (hN : 0 < I.N1) (hN12 : I.N1 ≤ I.N2)
    (hx : tabV QU2 0 ≤ tabV QU1 0) : ClsHyp I pU 2 (2 / 3) QU1 lU1 QU2 lU2 :=
  ⟨tabOK_of_pref h1 (by rw [clsF_pU, card_uns]; exact hc1),
   tabOK_of_pref h2 (by rw [clsF_pU, card_uns]; exact hc2), hl1, hl2, hN, hN12, cls_U, hx⟩

theorem clsHyp_T {I : Iv} {QT1 lT1 QT2 lT2 a1 a2 : ℕ} (h1 : PrefE I.N1 pT QT1 lT1 a1)
    (h2 : PrefE I.N2 pT QT2 lT2 a2) (hc1 : (I.N1 + 3) / 6 ≤ lT1) (hc2 : (I.N2 + 3) / 6 ≤ lT2)
    (hl1 : 1 ≤ lT1) (hl2 : 1 ≤ lT2) (hN : 0 < I.N1) (hN12 : I.N1 ≤ I.N2)
    (hx : tabV QT2 0 ≤ tabV QT1 0) : ClsHyp I pT 1 (1 / 2) QT1 lT1 QT2 lT2 :=
  ⟨tabOK_of_pref h1 (by rw [clsF_pT, card_tts]; exact hc1),
   tabOK_of_pref h2 (by rw [clsF_pT, card_tts]; exact hc2), hl1, hl2, hN, hN12, cls_T, hx⟩

end Erdos883.Mid
