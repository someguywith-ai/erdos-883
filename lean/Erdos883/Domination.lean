import Erdos883.Lists
import Erdos883.AssemblyCn
import Mathlib.Data.Finset.Max

set_option linter.unusedSectionVars false

/-!
# Rank domination, forced vertices, m-ranges, Lemma D (agent L5)

Steps 3, 4, 6, 7, 8 of P2's proof that `C(n)` implies the statement at `n`
(agents/p2/REPORT.md §2). Everything is abstract: `α` is any linear order, `V : Finset α` a
finite universe (the units `U` or the class `T`, ordered by the `(ρ, x)` key or any total
order), and `rk V x = #{v ∈ V | v ≤ x}` the 1-based rank (rank 1 = smallest).
-/

namespace Erdos883
namespace Dom

open Finset

/-! ## (a) Rank domination -/

section Rank

variable {α : Type*} [LinearOrder α]

/-- 1-based rank of `x` in the finite universe `V`. -/
def rk (V : Finset α) (x : α) : ℕ := (V.filter (· ≤ x)).card

lemma rk_le_of_subset {S V : Finset α} (h : S ⊆ V) (x : α) : rk S x ≤ rk V x :=
  card_le_card (filter_subset_filter _ h)

lemma rk_mono (V : Finset α) {x y : α} (h : x ≤ y) : rk V x ≤ rk V y :=
  card_le_card (fun z hz => by
    simp only [mem_filter] at hz ⊢; exact ⟨hz.1, le_trans hz.2 h⟩)

lemma rk_le_card (V : Finset α) (x : α) : rk V x ≤ V.card := card_filter_le _ _

lemma rk_pos {V : Finset α} {x : α} (hx : x ∈ V) : 1 ≤ rk V x :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩

/-- Ranks are strictly monotone on the universe. -/
lemma rk_lt_rk {V : Finset α} {x y : α} (hy : y ∈ V) (h : x < y) : rk V x < rk V y := by
  unfold rk
  apply card_lt_card
  refine ⟨fun z hz => by
    simp only [mem_filter] at hz ⊢; exact ⟨hz.1, le_trans hz.2 h.le⟩, fun hsub => ?_⟩
  have := (mem_filter.mp (hsub (mem_filter.mpr ⟨hy, le_rfl⟩))).2
  exact absurd h (not_lt.mpr this)

lemma rk_injOn {V : Finset α} {x y : α} (hx : x ∈ V) (hy : y ∈ V) (h : rk V x = rk V y) :
    x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (rk_lt_rk hy hxy).ne
  · exact hxy
  · exact absurd h (rk_lt_rk hx hxy).ne'

/-- At most `y - 1` elements of the universe have rank `< y`. -/
lemma card_rk_lt (V : Finset α) (y : ℕ) : (V.filter fun v => rk V v < y).card ≤ y - 1 := by
  have h : ((V.filter fun v => rk V v < y).image (rk V)) ⊆ Finset.Ico 1 y := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    rw [mem_filter] at hv
    exact mem_Ico.mpr ⟨rk_pos hv.1, hv.2⟩
  have := card_le_card h
  rw [card_image_of_injOn (fun a ha b hb hab =>
    rk_injOn (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab), Nat.card_Ico] at this
  exact this

/-- Ascending sort of a finset (core `mergeSort`; Mathlib's `Finset.sort` is not built here). -/
noncomputable def srt (S : Finset α) : List α := S.toList.mergeSort (fun a b => decide (a ≤ b))

lemma srt_perm (S : Finset α) : (srt S).Perm S.toList := List.mergeSort_perm _ _

@[simp] lemma length_srt (S : Finset α) : (srt S).length = S.card := by
  rw [srt, List.length_mergeSort, Finset.length_toList]

@[simp] lemma mem_srt {S : Finset α} {x : α} : x ∈ srt S ↔ x ∈ S := by
  rw [srt, List.mem_mergeSort, Finset.mem_toList]

lemma srt_nodup (S : Finset α) : (srt S).Nodup := (srt_perm S).nodup_iff.mpr S.nodup_toList

lemma srt_pairwise_le (S : Finset α) : (srt S).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : α => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
    (fun a b => by simpa using le_total a b) S.toList
  exact this.imp (fun h => by simpa using h)

lemma srt_pairwise_lt (S : Finset α) : (srt S).Pairwise (· < ·) :=
  ((srt_pairwise_le S).and (srt_nodup S)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

lemma srt_lt {S : Finset α} {i j : ℕ} (hij : i < j) (hj : j < (srt S).length) :
    (srt S)[i] < (srt S)[j] :=
  List.pairwise_iff_getElem.mp (srt_pairwise_lt S) i j (by omega) hj hij

lemma srt_le {S : Finset α} {i j : ℕ} (hij : i ≤ j) (hj : j < (srt S).length) :
    (srt S)[i] ≤ (srt S)[j] := by
  rcases Nat.lt_or_ge i j with h | h
  · exact (srt_lt h hj).le
  · have : i = j := by omega
    subst this; exact le_rfl

lemma srt_getElem_mem (S : Finset α) (i : ℕ) (hi : i < (srt S).length) : (srt S)[i] ∈ S :=
  mem_srt.mp (List.getElem_mem _)

lemma srt_last {S : Finset α} (h : S.Nonempty) :
    (srt S)[S.card - 1]'(by rw [length_srt]; have := h.card_pos; omega) = S.max' h := by
  apply le_antisymm
  · exact S.le_max' _ (srt_getElem_mem _ _ _)
  · obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (mem_srt.mpr (S.max'_mem h))
    rw [← hjx]
    exact srt_le (by rw [length_srt] at hj; omega) _

/-- The `(i+1)`-th smallest element of `S` (index `i` of `srt S`) has rank `i + 1` in `S`. -/
lemma rk_srt_self (S : Finset α) (i : ℕ) (hi : i < (srt S).length) :
    rk S (srt S)[i] = i + 1 := by
  set l := srt S with hl
  have key : S.filter (· ≤ l[i]) = (l.take (i + 1)).toFinset := by
    ext x
    simp only [mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hle⟩
      have hxl : x ∈ l := mem_srt.mpr hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxl
      have hji : j ≤ i := by
        by_contra hc
        exact absurd hle (not_le.mpr (srt_lt (by omega) hj))
      exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩
    · intro hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
      simp only [List.length_take] at hj
      simp only [List.getElem_take] at hjx
      subst hjx
      exact ⟨srt_getElem_mem _ _ _, srt_le (by omega) hi⟩
  unfold rk
  rw [key, List.toFinset_card_of_nodup ((srt_nodup S).sublist (List.take_sublist _ _)),
    List.length_take]
  omega

/-- **Rank domination** (P2 step 3, R1 Domination (i)–(ii)): in a subset `S ⊆ V`, the element of
index `i` of the ascending sort (the `(k-i)`-th largest, `k = |S|`) has rank `≥ i + 1` in `V`.
Equivalently the `i`-th largest (1-based) has rank `≥ k - i + 1`. -/
theorem rank_domination {S V : Finset α} (hSV : S ⊆ V) (i : ℕ) (hi : i < (srt S).length) :
    i + 1 ≤ rk V (srt S)[i] :=
  (rk_srt_self S i hi).symm.le.trans (rk_le_of_subset hSV _)

/-- `i`-th largest form (1-based `i`): rank `≥ k - i + 1`. -/
theorem rank_domination_largest {S V : Finset α} (hSV : S ⊆ V) (i : ℕ) (hi1 : 1 ≤ i)
    (hik : i ≤ S.card) :
    S.card - i + 1 ≤ rk V ((srt S)[S.card - i]'(by rw [length_srt]; omega)) :=
  rank_domination hSV _ _

/-- **Top-`K` window**: if `|S| ≥ c` (and `K ≤ |S|`), the `i`-th entry (`i < K`, ascending) of the
top `K` elements of `S` has rank `≥ c - K + i + 1`. With `c = k`: the top-`j` bridges have ranks
dominating the model ranks `k-j+1, …, k`. -/
theorem rank_domination_top {S V : Finset α} (hSV : S ⊆ V) {K c : ℕ} (hK : K ≤ S.card)
    (hc : c ≤ S.card) (i : ℕ) (hi : i < K) :
    c - K + i + 1 ≤ rk V ((srt S)[S.card - K + i]'(by rw [length_srt]; omega)) :=
  le_trans (by omega) (rank_domination hSV _ _)

/-- Deletion form (R1 Domination (ii)): `S = V \ D` with at most `r` deleted elements of `V`;
the top-`K` window of the survivors dominates the model ranks `|V|-r-K+1, …, |V|-r`. -/
theorem rank_domination_sdiff {V D : Finset α} {r : ℕ} (hD : (V ∩ D).card ≤ r) {K : ℕ}
    (hK : K ≤ (V \ D).card) (i : ℕ) (hi : i < K) :
    V.card - r - K + i + 1 ≤
      rk V ((srt (V \ D))[(V \ D).card - K + i]'(by rw [length_srt]; omega)) := by
  have hc : V.card - r ≤ (V \ D).card := by
    have := card_sdiff_add_card_inter V D
    omega
  exact rank_domination_top sdiff_subset hK hc i hi

/-- `rank(max S) ≥ |S|` (e.g. `rank(u*) ≥ k`). -/
theorem rk_max'_ge {S V : Finset α} (hSV : S ⊆ V) (h : S.Nonempty) :
    S.card ≤ rk V (S.max' h) :=
  le_trans (card_le_card (fun x hx => mem_filter.mpr ⟨hx, S.le_max' x hx⟩))
    (rk_le_of_subset hSV _)

/-- Every element of `S` is at most `max' S`, hence every element of `S.erase (max' S)` has rank
`< rank(max' S)` in any universe containing `S`. -/
lemma rk_lt_rk_max' {S V : Finset α} (hSV : S ⊆ V) (h : S.Nonempty) {x : α}
    (hx : x ∈ S.erase (S.max' h)) : rk V x < rk V (S.max' h) := by
  rw [mem_erase] at hx
  exact rk_lt_rk (hSV (S.max'_mem h)) (lt_of_le_of_ne (S.le_max' x hx.2) hx.1)

/-- The rank-space model: in `V = Icc 1 N ⊆ ℕ`, `rk V x = x` for `x ≤ N`. -/
lemma rk_Icc {N x : ℕ} (hx : x ≤ N) : rk (Finset.Icc 1 N) x = x := by
  unfold rk
  have : (Finset.Icc 1 N).filter (· ≤ x) = Finset.Icc 1 x := by
    ext z; simp only [mem_filter, mem_Icc]; omega
  rw [this, Nat.card_Icc]; omega

end Rank

/-! ## (c) Lemma X: forced defect partners -/

section LemmaX

variable {α : Type*} [LinearOrder α]

/-- **Lemma X, `τ_def` form** (P2 step 4). `C ⊆ V` is the set of `T`-elements coprime to `u*`,
`D` the deleted ones, at most `r` of them in `C`. If more than `r` elements of `C` have rank
`≥ x`, then `C \ D` is nonempty and its top element `τ_def` has rank `≥ x`. -/
theorem lemmaX_tau {C D V : Finset α} (_hCV : C ⊆ V) {r x : ℕ} (hD : (C ∩ D).card ≤ r)
    (hx : r < (C.filter fun c => x ≤ rk V c).card) :
    ∃ h : (C \ D).Nonempty, x ≤ rk V ((C \ D).max' h) := by
  classical
  set F := C.filter fun c => x ≤ rk V c
  have hFD : (F ∩ D).card ≤ r :=
    le_trans (card_le_card (inter_subset_inter_right (filter_subset _ _))) hD
  have hne : (F \ D).Nonempty := by
    rw [← card_pos]
    have := card_sdiff_add_card_inter F D
    omega
  obtain ⟨τ, hτ⟩ := hne
  rw [mem_sdiff, mem_filter] at hτ
  have hτ' : τ ∈ C \ D := mem_sdiff.mpr ⟨hτ.1.1, hτ.2⟩
  refine ⟨⟨τ, hτ'⟩, le_trans hτ.1.2 (rk_mono V ((C \ D).le_max' τ hτ'))⟩

/-- At least `|C| - (y - 1)` elements of `C ⊆ V` have rank `≥ y` in `V`. -/
lemma card_filter_rk_ge {C V : Finset α} (hCV : C ⊆ V) (y : ℕ) :
    C.card - (y - 1) ≤ (C.filter fun c => y ≤ rk V c).card := by
  have h1 := card_filter_add_card_filter_not (s := C) (fun c => y ≤ rk V c)
  have h2 : (C.filter fun c => ¬ y ≤ rk V c).card ≤ y - 1 := by
    refine le_trans (card_le_card ?_) (card_rk_lt C y)
    intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, lt_of_le_of_lt (rk_le_of_subset hCV c) (not_le.mp hc.2)⟩
  omega

/-- **Lemma X, `τ_def` form, counting version** (mode P: `X = c - r`). If `|C| ≥ c > r` then the
top surviving element of `C` has rank `≥ c - r`. -/
theorem lemmaX_tau_card {C D V : Finset α} (hCV : C ⊆ V) {r c : ℕ} (hD : (C ∩ D).card ≤ r)
    (hc : c ≤ C.card) (hr : r < c) :
    ∃ h : (C \ D).Nonempty, c - r ≤ rk V ((C \ D).max' h) := by
  refine lemmaX_tau hCV hD ?_
  have := card_filter_rk_ge hCV (c - r)
  omega

/-- **Lemma X, `u'` form** (P2 step 4). `S ⊆ V` (in use: `S = U_A \ {u*}`, `|S| = k - 1`),
all of rank `< R` (`R = rank(u*)`), `P` = "coprime to `u*`". If
`(y - 1) + #{v ∈ V | y ≤ rank v < R, ¬ P v} < |S|` (i.e. `≤ k - 2`), then some element of `S`
satisfies `P`, and the top such element `u'` has rank `≥ y`. -/
theorem lemmaX_u' {S V : Finset α} (hSV : S ⊆ V) (P : α → Prop) [DecidablePred P] {R y : ℕ}
    (hR : ∀ s ∈ S, rk V s < R)
    (hy : (y - 1) + (V.filter fun v => y ≤ rk V v ∧ rk V v < R ∧ ¬ P v).card < S.card) :
    ∃ h : (S.filter P).Nonempty, y ≤ rk V ((S.filter P).max' h) := by
  classical
  -- split `S` into rank `< y`, bad (non-`P`, rank `≥ y`), good (`P`, rank `≥ y`)
  have hlow : (S.filter fun s => rk V s < y).card ≤ y - 1 :=
    le_trans (card_le_card (filter_subset_filter _ hSV)) (card_rk_lt V y)
  have hbad : (S.filter fun s => y ≤ rk V s ∧ ¬ P s).card ≤
      (V.filter fun v => y ≤ rk V v ∧ rk V v < R ∧ ¬ P v).card := by
    apply card_le_card
    intro s hs
    rw [mem_filter] at hs ⊢
    exact ⟨hSV hs.1, hs.2.1, hR s hs.1, hs.2.2⟩
  have hcover : S ⊆ (S.filter fun s => rk V s < y) ∪ (S.filter fun s => y ≤ rk V s ∧ ¬ P s) ∪
      (S.filter fun s => y ≤ rk V s ∧ P s) := by
    intro s hs
    simp only [mem_union, mem_filter]
    by_cases h1 : rk V s < y
    · exact Or.inl (Or.inl ⟨hs, h1⟩)
    · by_cases h2 : P s
      · exact Or.inr ⟨hs, not_lt.mp h1, h2⟩
      · exact Or.inl (Or.inr ⟨hs, not_lt.mp h1, h2⟩)
  have hc := card_le_card hcover
  have hu := card_union_le ((S.filter fun s => rk V s < y) ∪
    (S.filter fun s => y ≤ rk V s ∧ ¬ P s)) (S.filter fun s => y ≤ rk V s ∧ P s)
  have hu2 := card_union_le (S.filter fun s => rk V s < y)
    (S.filter fun s => y ≤ rk V s ∧ ¬ P s)
  have hgood : (S.filter fun s => y ≤ rk V s ∧ P s).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨u, hu⟩ := hgood
  rw [mem_filter] at hu
  have hu' : u ∈ S.filter P := mem_filter.mpr ⟨hu.1, hu.2.2⟩
  exact ⟨⟨u, hu'⟩, le_trans hu.2.1 (rk_mono V ((S.filter P).le_max' u hu'))⟩

/-- **Lemma X, `u'` form, counting version** (mode P: `Y = k - 1 - (N - c)`): if at most `e`
elements of the universe fail `P` and `(y - 1) + e < |S|`, then `u'` exists with rank `≥ y`. -/
theorem lemmaX_u'_card {S V : Finset α} (hSV : S ⊆ V) (P : α → Prop) [DecidablePred P]
    {R y e : ℕ} (hR : ∀ s ∈ S, rk V s < R) (he : (V.filter fun v => ¬ P v).card ≤ e)
    (hy : (y - 1) + e < S.card) :
    ∃ h : (S.filter P).Nonempty, y ≤ rk V ((S.filter P).max' h) := by
  refine lemmaX_u' hSV P hR (lt_of_le_of_lt ?_ hy)
  have : (V.filter fun v => y ≤ rk V v ∧ rk V v < R ∧ ¬ P v).card ≤
      (V.filter fun v => ¬ P v).card :=
    card_le_card (fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.2.2⟩)
  omega

/-- **Lemma X, `u'` form, packaged for the UU strategy.** `U_A ⊆ U` with `|U_A| = k ≥ 1`,
`u* = max U_A`, `R = rank(u*)`. If `(y-1) + #{v ∈ U | y ≤ rank v < R, ¬ P v} ≤ k - 2` then
`u' = max {v ∈ U_A \ {u*} | P v}` exists and has rank `≥ y`. -/
theorem lemmaX_u'_top {UA U : Finset α} (hUA : UA ⊆ U) (hne : UA.Nonempty)
    (P : α → Prop) [DecidablePred P] {y : ℕ}
    (hy : (y - 1) + (U.filter fun v => y ≤ rk U v ∧ rk U v < rk U (UA.max' hne) ∧ ¬ P v).card
      + 2 ≤ UA.card) :
    ∃ h : ((UA.erase (UA.max' hne)).filter P).Nonempty,
      y ≤ rk U (((UA.erase (UA.max' hne)).filter P).max' h) := by
  have hcard : (UA.erase (UA.max' hne)).card = UA.card - 1 :=
    card_erase_of_mem (UA.max'_mem hne)
  exact lemmaX_u' ((erase_subset _ _).trans hUA) P
    (fun s hs => rk_lt_rk_max' hUA hne hs) (by omega)

end LemmaX

/-! ## (b) Chains, sub-domination, goodness transfer -/

section Chains

variable {β γ : Type*}

lemma forall₂_iff_getElem {R : β → γ → Prop} {l : List β} {l' : List γ} :
    List.Forall₂ R l l' ↔ l.length = l'.length ∧
      ∀ i (h₁ : i < l.length) (h₂ : i < l'.length), R l[i] l'[i] := by
  rw [List.forall₂_iff_get]; simp [List.get_eq_getElem]

/-- Demands of a chain `c₀, c₁, …`: one demand per consecutive pair, value `g cₖ cₖ₊₁`. -/
def chainDem (g : β → β → γ) (c : List β) : List γ := List.zipWith g c c.tail

@[simp] lemma length_chainDem (g : β → β → γ) (c : List β) :
    (chainDem g c).length = c.length - 1 := by
  simp [chainDem]

@[simp] lemma getElem_chainDem (g : β → β → γ) (c : List β) (k : ℕ)
    (hk : k < (chainDem g c).length) :
    (chainDem g c)[k] = g (c[k]'(by simp at hk; omega)) (c[k + 1]'(by simp at hk; omega)) := by
  simp [chainDem]

lemma chainDem_cons_cons (g : β → β → γ) (a b : β) (l : List β) :
    chainDem g (a :: b :: l) = g a b :: chainDem g (b :: l) := rfl

lemma chainDem_append_single (g : β → β → γ) (c : List β) (a : β) (hc : c ≠ []) :
    chainDem g (c ++ [a]) = chainDem g c ++ [g (c.getLast hc) a] := by
  apply List.ext_getElem
  · simp; have : 0 < c.length := List.length_pos_iff.mpr hc
    omega
  · intro k h1 h2
    simp only [getElem_chainDem, List.getElem_append]
    simp only [length_chainDem, List.length_append, List.length_singleton] at h1 h2
    by_cases hk : k < c.length - 1
    · simp [hk, show k < c.length by omega, show k + 1 < c.length by omega]
    · have hk' : k = c.length - 1 := by omega
      subst hk'
      simp [show c.length - 1 < c.length by omega, List.getLast_eq_getElem,
        show ¬ (c.length - 1 + 1 < c.length) from by omega]

variable [Preorder β] [Preorder γ]

/-- **Position-wise domination** (P2 step 6): raising every chain entry raises every demand,
for a bound `g` monotone in both (rank) arguments. -/
theorem chainDem_forall₂ {g : β → β → γ} (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b')
    {c c' : List β} (h : List.Forall₂ (· ≤ ·) c c') :
    List.Forall₂ (· ≤ ·) (chainDem g c) (chainDem g c') := by
  rw [forall₂_iff_getElem] at h ⊢
  refine ⟨by simp [h.1], fun k h1 h2 => ?_⟩
  simp only [getElem_chainDem]
  simp at h1 h2
  exact hg _ _ _ _ (h.2 _ _ _) (h.2 _ _ _)

/-- `A` sub-dominates `M`: `A` is obtained from `M` by deleting some entries and raising the
others (in order). This is the injection-domination of Lemma 3.5(b) / R1's L2. -/
def SubDom (M A : List γ) : Prop := ∃ Z : List γ, Z.Sublist M ∧ List.Forall₂ (· ≤ ·) Z A

lemma SubDom.refl (M : List γ) : SubDom M M :=
  ⟨M, List.Sublist.refl M, List.forall₂_same.mpr (fun _ _ => le_rfl)⟩

lemma SubDom.of_forall₂ {M A : List γ} (h : List.Forall₂ (· ≤ ·) M A) : SubDom M A :=
  ⟨M, List.Sublist.refl M, h⟩

lemma SubDom.of_sublist {M A : List γ} (h : A.Sublist M) : SubDom M A :=
  ⟨A, h, List.forall₂_same.mpr (fun _ _ => le_rfl)⟩

lemma SubDom.append {M M' A A' : List γ} (h : SubDom M A) (h' : SubDom M' A') :
    SubDom (M ++ M') (A ++ A') := by
  obtain ⟨Z, hZ, hZA⟩ := h
  obtain ⟨Z', hZ', hZA'⟩ := h'
  exact ⟨Z ++ Z', hZ.append hZ', List.rel_append hZA hZA'⟩

lemma SubDom.cons {a a' : γ} {M A : List γ} (ha : a ≤ a') (h : SubDom M A) :
    SubDom (a :: M) (a' :: A) := by
  simpa using (SubDom.of_forall₂ (List.Forall₂.cons ha List.Forall₂.nil)).append h

/-- Dropping an entry of the model. -/
lemma SubDom.drop_cons (a : γ) {M A : List γ} (h : SubDom M A) : SubDom (a :: M) A := by
  obtain ⟨Z, hZ, hZA⟩ := h
  exact ⟨Z, hZ.cons a, hZA⟩

private lemma forall₂_sublist_aux {Z A A' : List γ} (h : List.Forall₂ (· ≤ ·) Z A)
    (hs : A'.Sublist A) : ∃ Z', Z'.Sublist Z ∧ List.Forall₂ (· ≤ ·) Z' A' := by
  induction hs generalizing Z with
  | slnil => exact ⟨[], List.nil_sublist _, List.Forall₂.nil⟩
  | cons a _ ih =>
    cases h with
    | cons _ h' =>
      obtain ⟨Z', hZ', hf⟩ := ih h'
      exact ⟨Z', hZ'.cons _, hf⟩
  | cons_cons a _ ih =>
    cases h with
    | cons hab h' =>
      obtain ⟨Z', hZ', hf⟩ := ih h'
      exact ⟨_ :: Z', hZ'.cons_cons _, List.Forall₂.cons hab hf⟩

private lemma forall₂_trans_aux {X Y W : List γ} (h1 : List.Forall₂ (· ≤ ·) X Y)
    (h2 : List.Forall₂ (· ≤ ·) Y W) : List.Forall₂ (· ≤ ·) X W := by
  induction h1 generalizing W with
  | nil => cases h2; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2' => exact List.Forall₂.cons (le_trans hab hbc) (ih h2')

lemma SubDom.trans {M A B : List γ} (h : SubDom M A) (h' : SubDom A B) : SubDom M B := by
  obtain ⟨Z, hZ, hZA⟩ := h
  obtain ⟨Z₂, hZ₂, hZB⟩ := h'
  obtain ⟨Z', hZ', hf⟩ := forall₂_sublist_aux hZA hZ₂
  exact ⟨Z', hZ'.trans hZ, forall₂_trans_aux hf hZB⟩

/-- Prefix domination of chains (used for m-ranges, P2 step 7): if the actual chain `c'` is no
longer than the model chain `c` and dominates it entrywise on its length, then the actual chain
demands sub-dominate the model chain demands (the model's extra trailing demands are dropped). -/
theorem chainDem_subDom_prefix {g : β → β → γ}
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') {c c' : List β}
    (hlen : c'.length ≤ c.length) (h : ∀ k (hk : k < c'.length), c[k]'(by omega) ≤ c'[k]) :
    SubDom (chainDem g c) (chainDem g c') := by
  refine ⟨(chainDem g c).take (c'.length - 1), List.take_sublist _ _, ?_⟩
  rw [forall₂_iff_getElem]
  refine ⟨by simp; omega, fun k h1 h2 => ?_⟩
  simp only [List.getElem_take, getElem_chainDem]
  simp at h1 h2
  exact hg _ _ _ _ (h k (by omega)) (h (k + 1) (by omega))

/-- Extension of chains (used for family C, P2 step 8): the actual chain `c'` is at least as long
as the model chain `c ≠ []`, dominates it entrywise on the model's length, and each of the
`|c'| - |c|` extra demands is `≥ lam`. Then the actual demands dominate the model demands
followed by `|c'| - |c|` copies of `lam`. -/
theorem chainDem_extend {g : β → β → γ}
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') {c c' : List β} (hc : c ≠ [])
    (hlen : c.length ≤ c'.length) (h : ∀ k (hk : k < c.length), c[k] ≤ c'[k]'(by omega))
    {lam : γ} (hlam : ∀ k (hk : k + 1 < c'.length), c.length - 1 ≤ k →
      lam ≤ g (c'[k]'(by omega)) c'[k + 1]) :
    List.Forall₂ (· ≤ ·) (chainDem g c ++ List.replicate (c'.length - c.length) lam)
      (chainDem g c') := by
  have hc0 : 0 < c.length := List.length_pos_iff.mpr hc
  rw [forall₂_iff_getElem]
  refine ⟨by simp; omega, fun k h1 h2 => ?_⟩
  simp only [List.length_append, length_chainDem, List.length_replicate] at h1
  rw [List.getElem_append]
  split_ifs with hk
  · simp only [getElem_chainDem]
    simp at hk h2
    exact hg _ _ _ _ (h k (by omega)) (h (k + 1) (by omega))
  · simp only [List.getElem_replicate, getElem_chainDem]
    simp at hk h2
    exact hlam k (by omega) (by omega)

end Chains

section GoodTransfer

variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- **Goodness transfer** (DGood monotonicity): a sub-dominating list of a `Δ`-good list is
`Δ`-good. -/
theorem SubDom.dgood {Δ : α} {M A : List α} (hM : DGood Δ (M : Multiset α)) (h : SubDom M A) :
    DGood Δ (A : Multiset α) := by
  obtain ⟨Z, hZ, hZA⟩ := h
  exact DGood.of_le_forall₂ hM (Multiset.coe_le.mpr hZ.subperm) hZA

theorem SubDom.good {M A : List α} (hM : GoodL (M : Multiset α)) (h : SubDom M A) :
    GoodL (A : Multiset α) := SubDom.dgood hM h

/-- A model list plus `e` extra entries each `≥ e + τ`, ... is handled by `shift_lemma`; this
is the bare goodness of `M ++ replicate e lam` when `M` is `e`-good and `lam ≥ e`. -/
theorem good_append_replicate {M : List α} {e : ℕ} {lam : α} (hM : DGood (e : α) (M : Multiset α))
    (hlam : e = 0 ∨ (e : α) ≤ lam) :
    GoodL ((M ++ List.replicate e lam : List α) : Multiset α) := by
  have := shift_lemma (τ := 0) (Θ := 0) (I := lam) (Ins := (List.replicate e lam : Multiset α)) hM
    (fun x hx => by
      rw [Multiset.mem_coe, List.mem_replicate] at hx
      exact le_of_eq hx.2.symm)
    (fun i => by simp) (by simp) (by simp) (by
      rcases hlam with h0 | hl
      · left; simp [h0]
      · right; simpa using hl)
  simpa [← Multiset.coe_add] using this

end GoodTransfer

/-- `GoodList` (AssemblyCn, over `ℕ`-valued bounds `lam 0, …, lam (m-1)`) is `GoodL` of the
integer list. -/
theorem goodList_iff_good (m : ℕ) (lam : ℕ → ℕ) :
    Assembly.GoodList m lam ↔
      GoodL ((((List.range m).map fun d => (lam d : ℤ)) : List ℤ) : Multiset ℤ) := by
  unfold Assembly.GoodList GoodL DGood
  have key : ∀ i : ℕ, (((((List.range m).map fun d => (lam d : ℤ)) : List ℤ) : Multiset ℤ).filter
      (· < (i : ℤ) + 1 + 0)).card = ((Finset.range m).filter fun d => lam d ≤ i).card := by
    intro i
    have hR : ((Finset.range m).filter fun d => lam d ≤ i).card =
        ((List.range m).filter fun d => decide (lam d ≤ i)).length := by
      rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
        Multiset.filter_coe, Multiset.coe_card]
    rw [hR, Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro d _
    simp only [Function.comp, decide_eq_decide]
    omega
  constructor
  · intro h i; rw [key]; exact h i
  · intro h v; rw [← key]; exact h v

/-! ## (d), (e) Interleave domination: m-ranges and Lemma D -/

section ILDom

variable {β γ : Type*}

lemma getElem_IL (l : List β) (k : ℕ) (hk : k < (IL l).length) :
    (IL l)[k] = l[ilIdx l.length k]'(ilIdx_lt (by simpa [IL_length] using hk)) := by
  simp [IL, ilF]

lemma IL_map (f : β → γ) (l : List β) : IL (l.map f) = (IL l).map f := by
  apply List.ext_getElem
  · simp [IL_length]
  · intro k h1 h2
    simp [getElem_IL]

lemma IL_forall₂ {R : β → γ → Prop} {x : List β} {y : List γ} (h : List.Forall₂ R x y) :
    List.Forall₂ R (IL x) (IL y) := by
  rw [forall₂_iff_getElem] at h ⊢
  refine ⟨by simp [IL_length, h.1], fun k h1 h2 => ?_⟩
  simp only [getElem_IL]
  have := h.2 (ilIdx x.length k) (ilIdx_lt (by simpa [IL_length] using h1))
    (by rw [← h.1]; exact ilIdx_lt (by simpa [IL_length] using h1))
  simpa [h.1] using this

variable [Preorder β]

/-- **General interleave domination.** Entry `k` of `IL` is a light (bottom) entry `x_{k/2}` for
odd `k` and a heavy (top) entry `x_{|x|-1-k/2}` for even `k`. So if `y` dominates `x` at the light
positions `q` with `2q+1 < n` and at the heavy positions `q` with `2q < n`, then the first `n`
entries of `IL y` dominate those of `IL x`. -/
theorem IL_dom_gen {x y : List β} {n : ℕ} (hnx : n ≤ x.length) (hny : n ≤ y.length)
    (hlo : ∀ q (hq : 2 * q + 1 < n), x[q]'(by omega) ≤ y[q]'(by omega))
    (hhi : ∀ q (hq : 2 * q < n), x[x.length - 1 - q]'(by omega) ≤ y[y.length - 1 - q]'(by omega))
    (k : ℕ) (hk : k < n) :
    (IL x)[k]'(by rw [IL_length]; omega) ≤ (IL y)[k]'(by rw [IL_length]; omega) := by
  simp only [getElem_IL]
  unfold ilIdx
  by_cases he : k % 2 = 0
  · simp only [he, ite_true]
    exact hhi (k / 2) (by omega)
  · simp only [he, ite_false]
    exact hlo (k / 2) (by omega)

/-- **m-range domination, entry form** (P2 step 7). The model list `x` is sorted, the actual list
`y` is shorter by `s` and `y_i ≥ x_{s+i}` (the actual window keeps the top part). Then the
entries of `IL y` dominate the first `|y|` entries of `IL x`. -/
theorem IL_dom_prefix_list {x y : List β} (hx : x.Pairwise (· ≤ ·)) {s : ℕ}
    (hlen : y.length + s = x.length) (hy : ∀ i (hi : i < y.length), x[s + i]'(by omega) ≤ y[i])
    (k : ℕ) (hk : k < y.length) :
    (IL x)[k]'(by rw [IL_length]; omega) ≤ (IL y)[k]'(by rw [IL_length]; omega) := by
  refine IL_dom_gen (n := y.length) (by omega) le_rfl (fun q hq => ?_) (fun q hq => ?_) k hk
  · refine le_trans ?_ (hy q (by omega))
    rcases Nat.eq_zero_or_pos s with h0 | hs
    · simp [h0]
    · exact List.pairwise_iff_getElem.mp hx q (s + q) (by omega) (by omega) (by omega)
  · have := hy (y.length - 1 - q) (by omega)
    refine le_of_eq_of_le ?_ this
    congr 1; omega

/-- **m-range domination, chain form** (P2 step 7, Lemma 3.5(b)): with a common or dominated
prefix `p ≤ p'` (e.g. the forced vertex `X`/`τ_def`), the chain demands of `p' ++ IL y`
sub-dominate those of `p ++ IL x`. -/
theorem IL_mrange_chain {g : β → β → γ} [Preorder γ]
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b')
    {p p' x y : List β} (hp : List.Forall₂ (· ≤ ·) p p') (hx : x.Pairwise (· ≤ ·)) {s : ℕ}
    (hlen : y.length + s = x.length) (hy : ∀ i (hi : i < y.length), x[s + i]'(by omega) ≤ y[i]) :
    SubDom (chainDem g (p ++ IL x)) (chainDem g (p' ++ IL y)) := by
  have hpl := hp.length_eq
  rw [forall₂_iff_getElem] at hp
  have hL : (p' ++ IL y).length ≤ (p ++ IL x).length := by
    simp only [List.length_append, IL_length]; omega
  refine chainDem_subDom_prefix hg hL (fun k hk => ?_)
  have hk' : k < p'.length + y.length := by simpa [IL_length] using hk
  by_cases h1 : k < p'.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hp.2 k (by omega) h1
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have := IL_dom_prefix_list hx hlen hy (k - p'.length) (by omega)
    simpa [hpl] using this

/-- **Last-element lemma, m-range form** (P2 step 7): `last(IL y) ≥ last(IL x)`. -/
theorem IL_last_prefix_list {x y : List β} (hx : x.Pairwise (· ≤ ·)) {s : ℕ}
    (hlen : y.length + s = x.length) (hy : ∀ i (hi : i < y.length), x[s + i]'(by omega) ≤ y[i])
    (hy0 : 0 < y.length) :
    (IL x)[x.length - 1]'(by rw [IL_length]; omega) ≤ (IL y)[y.length - 1]'(by rw [IL_length]; omega) := by
  simp only [getElem_IL, ilIdx_last hy0, ilIdx_last (show 0 < x.length by omega)]
  refine le_trans ?_ (hy _ (by omega))
  rcases Nat.eq_or_lt_of_le (show (x.length + 1) / 2 - 1 ≤ s + ((y.length + 1) / 2 - 1) by omega)
    with he | hlt
  · simp [he]
  · exact List.pairwise_iff_getElem.mp hx _ _ (by omega) (by omega) hlt

/-- **Lemma D, entry form** (P2 step 8): the actual list `y` is at least as long as the model
`x`, and dominates it at the light positions (`y_q ≥ x_q`, `2q+1 < |x|`) and at the heavy positions
(`y_{|y|-1-q} ≥ x_{|x|-1-q}`, `2q < |x|`). Then `IL y` dominates `IL x` on the first `|x|`
entries. (For the UU bridge list `(free…, u*)` the light condition never touches the top entry
`u*`, which is only compared through the heavy condition with `q = 0`.) -/
theorem IL_dom_ext {x y : List β} (hlen : x.length ≤ y.length)
    (hlo : ∀ q (hq : 2 * q + 1 < x.length), x[q] ≤ y[q]'(by omega))
    (hhi : ∀ q (hq : 2 * q < x.length), x[x.length - 1 - q] ≤ y[y.length - 1 - q]'(by omega))
    (k : ℕ) (hk : k < x.length) :
    (IL x)[k]'(by rw [IL_length]; omega) ≤ (IL y)[k]'(by rw [IL_length]; omega) :=
  IL_dom_gen le_rfl hlen hlo hhi k hk

/-- Common special case: `y` sorted and `x_i ≤ y_i` for all `i < |x|`; the heavy condition then
follows from sortedness. -/
theorem IL_dom_ext_sorted {x y : List β} (hy : y.Pairwise (· ≤ ·)) (hlen : x.length ≤ y.length)
    (hlo : ∀ i (hi : i < x.length), x[i] ≤ y[i]'(by omega)) (k : ℕ) (hk : k < x.length) :
    (IL x)[k]'(by rw [IL_length]; omega) ≤ (IL y)[k]'(by rw [IL_length]; omega) := by
  refine IL_dom_ext hlen (fun q hq => hlo q (by omega))
    (fun i hi => le_trans (hlo _ (by omega)) ?_) k hk
  rcases Nat.eq_or_lt_of_le (show x.length - 1 - i ≤ y.length - 1 - i by omega) with he | hlt
  · simp [he]
  · exact List.pairwise_iff_getElem.mp hy _ _ (by omega) (by omega) hlt

/-- **Lemma D, extra pairs** (P2 step 8). `y` sorted, `J₀ ≥ 1`. Every pair `(k, k+1)` of `IL y`
with `k ≥ J₀ - 1` has its light entry `≥ y_p` and its heavy entry `≥ y_{p+1}`, where
`p = (J₀ - 1)/2`; hence its demand is `≥ lam` as soon as `lam ≤ g y_p y_{p+1}` and
`lam ≤ g y_{p+1} y_p` (for symmetric `g` one condition). -/
theorem IL_extra_pair {g : β → β → γ} [Preorder γ]
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') {y : List β} (hy : y.Pairwise (· ≤ ·))
    {J₀ : ℕ} (_hJ₀ : 1 ≤ J₀) (k : ℕ) (hk1 : J₀ - 1 ≤ k) (hk2 : k + 1 < y.length) {lam : γ}
    (hlam1 : lam ≤ g (y[(J₀ - 1) / 2]'(by omega)) (y[(J₀ - 1) / 2 + 1]'(by omega)))
    (hlam2 : lam ≤ g (y[(J₀ - 1) / 2 + 1]'(by omega)) (y[(J₀ - 1) / 2]'(by omega))) :
    lam ≤ g ((IL y)[k]'(by rw [IL_length]; omega)) ((IL y)[k + 1]'(by rw [IL_length]; omega)) := by
  have hle : ∀ i j (hij : i ≤ j) (hj : j < y.length), y[i]'(by omega) ≤ y[j] := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with he | hlt
    · subst he; exact le_rfl
    · exact List.pairwise_iff_getElem.mp hy _ _ (by omega) hj hlt
  simp only [getElem_IL]
  unfold ilIdx
  by_cases he : k % 2 = 0
  · have he' : (k + 1) % 2 ≠ 0 := by omega
    simp only [he, he', ite_true, ite_false]
    exact le_trans hlam2 (hg _ _ _ _ (hle _ _ (by omega) _) (hle _ _ (by omega) _))
  · have he' : (k + 1) % 2 = 0 := by omega
    simp only [he, he', ite_true, ite_false]
    exact le_trans hlam1 (hg _ _ _ _ (hle _ _ (by omega) _) (hle _ _ (by omega) _))

/-- Index arithmetic for P2's `c = max(1, ⌊J₀/2⌋)`: with rank bounds `y_i ≥ b + 1 + i` one gets
`y_p ≥ b + c` and `y_{p+1} ≥ b + c + 1` for `p = (J₀-1)/2`. -/
lemma lemmaD_index {J₀ : ℕ} (hJ₀ : 1 ≤ J₀) : max 1 (J₀ / 2) ≤ (J₀ - 1) / 2 + 1 := by
  omega

/-- **Lemma D, chain form for an interleaved list** (P2 step 8). Model `x` (`|x| = J₀ ≥ 1`),
actual `y` sorted with `|y| = J > J₀`, `y` dominating `x` at the light and heavy positions as in
`IL_dom_ext`, and `lam` below both orders of `g y_p y_{p+1}`, `p = (J₀-1)/2`. Then the actual
chain demands dominate the model chain demands followed by `J - J₀` copies of `lam`.
(For `J = J₀` use `IL_dom_ext` + `chainDem_forall₂`.) -/
theorem lemmaD_IL {g : β → β → γ} [Preorder γ]
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') {x y : List β}
    (hy : y.Pairwise (· ≤ ·)) (hx0 : 1 ≤ x.length) (hJ : x.length < y.length)
    (hlo : ∀ q (hq : 2 * q + 1 < x.length), x[q] ≤ y[q]'(by omega))
    (hhi : ∀ q (hq : 2 * q < x.length), x[x.length - 1 - q] ≤ y[y.length - 1 - q]'(by omega))
    {lam : γ}
    (hlam1 : lam ≤ g (y[(x.length - 1) / 2]'(by omega)) (y[(x.length - 1) / 2 + 1]'(by omega)))
    (hlam2 : lam ≤ g (y[(x.length - 1) / 2 + 1]'(by omega)) (y[(x.length - 1) / 2]'(by omega))) :
    List.Forall₂ (· ≤ ·) (chainDem g (IL x) ++ List.replicate (y.length - x.length) lam)
      (chainDem g (IL y)) := by
  have hne : IL x ≠ [] := by
    intro h; have := congrArg List.length h; rw [IL_length, List.length_nil] at this; omega
  have hL : (IL x).length ≤ (IL y).length := by simp only [IL_length]; omega
  have hdom : ∀ k (hk : k < (IL x).length), (IL x)[k] ≤ (IL y)[k]'(by omega) :=
    fun k hk => IL_dom_ext hJ.le hlo hhi k (by simpa [IL_length] using hk)
  have hex : ∀ k (hk : k + 1 < (IL y).length), (IL x).length - 1 ≤ k →
      lam ≤ g ((IL y)[k]'(by omega)) (IL y)[k + 1] := fun k hk hk' =>
    IL_extra_pair hg hy hx0 k (by simpa [IL_length] using hk') (by simpa [IL_length] using hk)
      hlam1 hlam2
  have := chainDem_extend hg hne hL hdom hex
  simpa [IL_length] using this

/-- `lemmaD_IL` with the simple hypothesis `x_i ≤ y_i` for all `i < |x|`. -/
theorem lemmaD_IL_sorted {g : β → β → γ} [Preorder γ]
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') {x y : List β}
    (hy : y.Pairwise (· ≤ ·)) (hx0 : 1 ≤ x.length) (hJ : x.length < y.length)
    (hlo : ∀ i (hi : i < x.length), x[i] ≤ y[i]'(by omega)) {lam : γ}
    (hlam1 : lam ≤ g (y[(x.length - 1) / 2]'(by omega)) (y[(x.length - 1) / 2 + 1]'(by omega)))
    (hlam2 : lam ≤ g (y[(x.length - 1) / 2 + 1]'(by omega)) (y[(x.length - 1) / 2]'(by omega))) :
    List.Forall₂ (· ≤ ·) (chainDem g (IL x) ++ List.replicate (y.length - x.length) lam)
      (chainDem g (IL y)) := by
  refine lemmaD_IL hg hy hx0 hJ (fun q hq => hlo q (by omega)) (fun i hi => ?_) hlam1 hlam2
  refine le_trans (hlo _ (by omega)) ?_
  rcases Nat.eq_or_lt_of_le (show x.length - 1 - i ≤ y.length - 1 - i by omega) with he | hlt
  · simp [he]
  · exact List.pairwise_iff_getElem.mp hy _ _ (by omega) (by omega) hlt

/-- **Last-element lemma, extension form** (P2 step 8 pad): `last(IL y) ≥ last(IL x)` when `y` is
sorted, `|y| ≥ |x| ≥ 1` and `y_i ≥ x_i` for `i < |x|`. -/
theorem IL_last_ext {x y : List β} (hy : y.Pairwise (· ≤ ·)) (hx0 : 0 < x.length)
    (hlen : x.length ≤ y.length) (hlo : ∀ i (hi : i < x.length), x[i] ≤ y[i]'(by omega)) :
    (IL x)[x.length - 1]'(by rw [IL_length]; omega) ≤ (IL y)[y.length - 1]'(by rw [IL_length]; omega) := by
  simp only [getElem_IL, ilIdx_last hx0, ilIdx_last (show 0 < y.length by omega)]
  refine le_trans (hlo _ (by omega)) ?_
  rcases Nat.eq_or_lt_of_le (show (x.length + 1) / 2 - 1 ≤ (y.length + 1) / 2 - 1 by omega)
    with he | hlt
  · simp [he]
  · exact List.pairwise_iff_getElem.mp hy _ _ (by omega) (by omega) hlt

end ILDom

/-! ### The UU bridge pad in family C (P2 Lemma D: a gap and its repair)

In family C, UU shape, the model bridge list is `x = (b+1, …, b+j₀-2, k₀)` (ranks; `k₀ = b + j₀`)
and the actual one is `y = (free…, u*)` with free ranks `≥ b+1+i` and `rank(u*) ≥ k₀ + δ`,
`δ = r - r₀`. P2 claims `last(IL y) ≥ last(IL x)` for the pad. This **fails for `j₀ = 2`,
`δ = 1`**: then `x = (k₀)`, `last(IL x) = k₀`, but `y = (f, u*)`, `IL y = (u*, f)`, and
`last(IL y) = f` has rank only `≥ b + 1 = k₀ - 1`. Concretely (`b = 3`, `k₀ = 5`, `U_A` of ranks
`1..6`, `u* = 6`, `u' = 5`, free bridge `4`): -/

example : (IL [5]).getLast? = some 5 ∧ (IL [4, 6]).getLast? = some 4 := by decide

/-- The repair: for any `|y| = J ≥ 2` with `y_i ≥ b + 1 + i` on the free part `i < J - 1`,
`last(IL y) ≥ b + ⌈J/2⌉ ≥ b + 1`. So in family C, UU, `j₀ = 2`, `w ≥ 1`, the pad must use the
bridge rank `b + 1` (= `klo - 1`) instead of `klo`; for `j₀ ≥ 3` P2's pad is fine
(`IL_last_ext` with `IL_dom_ext`-style hypotheses, or this lemma). -/
theorem IL_last_free_profile {y : List ℕ} (b : ℕ) (hJ : 2 ≤ y.length)
    (hy : ∀ i (hi : i + 1 < y.length), b + 1 + i ≤ y[i]) :
    b + (y.length + 1) / 2 ≤ (IL y)[y.length - 1]'(by rw [IL_length]; omega) := by
  simp only [getElem_IL, ilIdx_last (show 0 < y.length by omega)]
  have := hy ((y.length + 1) / 2 - 1) (by omega)
  omega

/-! ### Top windows as rank lists (glue for the checker) -/

section Windows

variable {α : Type*} [LinearOrder α]

/-- The top `K` elements of `S`, ascending. -/
noncomputable def topWin (S : Finset α) (K : ℕ) : List α := (srt S).drop (S.card - K)

lemma length_topWin (S : Finset α) {K : ℕ} (hK : K ≤ S.card) : (topWin S K).length = K := by
  simp [topWin]; omega

lemma topWin_pairwise_lt (S : Finset α) (K : ℕ) : (topWin S K).Pairwise (· < ·) :=
  (srt_pairwise_lt S).sublist (List.drop_sublist _ _)

lemma topWin_subset (S : Finset α) (K : ℕ) {x : α} (hx : x ∈ topWin S K) : x ∈ S :=
  mem_srt.mp (List.mem_of_mem_drop hx)

/-- Ranks along the top window are strictly increasing (so the rank list is sorted). -/
lemma topWin_rk_pairwise {S V : Finset α} (hSV : S ⊆ V) (K : ℕ) :
    ((topWin S K).map (rk V)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine (topWin_pairwise_lt S K).imp_of_mem (fun {a b} _ hb hab => ?_)
  exact rk_lt_rk (hSV (topWin_subset S K hb)) hab

/-- **Rank domination for the top window**: if `|S| ≥ c` then entry `i` of the top-`K` window has
rank `≥ c - K + i + 1`, i.e. the rank list dominates the model `(c-K+1, …, c)` entrywise. -/
theorem topWin_rank_domination {S V : Finset α} (hSV : S ⊆ V) {K c : ℕ} (hK : K ≤ S.card)
    (hc : c ≤ S.card) (i : ℕ) (hi : i < (topWin S K).length) :
    c - K + i + 1 ≤ rk V (topWin S K)[i] := by
  have hl := length_topWin S hK
  simp only [topWin, List.getElem_drop]
  exact rank_domination_top hSV hK hc i (by omega)

/-- Model-list form: `List.Forall₂ (· ≤ ·) (model ranks c-K+1..c) (actual ranks)`. -/
theorem topWin_forall₂ {S V : Finset α} (hSV : S ⊆ V) {K c : ℕ} (hK : K ≤ S.card)
    (hc : c ≤ S.card) :
    List.Forall₂ (· ≤ ·) ((List.range K).map fun i => c - K + i + 1)
      ((topWin S K).map (rk V)) := by
  rw [forall₂_iff_getElem]
  have hl := length_topWin S hK
  refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
  simp only [List.getElem_map, List.getElem_range]
  exact topWin_rank_domination hSV hK hc i (by simp at h2; omega)

/-- The top element of a nonempty top window is `max' S`. -/
lemma topWin_last {S : Finset α} (h : S.Nonempty) {K : ℕ} (hK0 : 0 < K) (hK : K ≤ S.card) :
    (topWin S K)[K - 1]'(by rw [length_topWin S hK]; omega) = S.max' h := by
  simp only [topWin, List.getElem_drop]
  rw [← srt_last h]
  congr 1; omega

end Windows

/-! ### Composition template: a bridge chain (P2 steps 3 + 6) -/

/-- Model rank window `(c-K+1, …, c)`. -/
def modelWin (c K : ℕ) : List ℕ := (List.range K).map fun i => c - K + i + 1

/-- **Bridge chain domination (template).** `U_A ⊆ U`, `|U_A| ≥ k₀`, `j ≤ |U_A|`; the actual
bridges are the top `j` of `U_A` in IL order. For any rank bound `g` monotone in both arguments,
the actual chain's rank-level demands dominate, entry by entry, the model chain
`IL(k₀-j+1, …, k₀)`. (The vertex-level count `≥ g (rk u) (rk u')` is the pool-bound lemma;
`IL_map` converts between `IL` of vertices and `IL` of ranks.) -/
theorem bridge_chain_dom {α γ : Type*} [LinearOrder α] [Preorder γ] {UA U : Finset α}
    (hUA : UA ⊆ U) {j k₀ : ℕ} (hj : j ≤ UA.card) (hk : k₀ ≤ UA.card) {g : ℕ → ℕ → γ}
    (hg : ∀ a a' b b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') :
    List.Forall₂ (· ≤ ·) (chainDem g (IL (modelWin k₀ j)))
      (chainDem g ((IL (topWin UA j)).map (rk U))) := by
  rw [← IL_map]
  exact chainDem_forall₂ hg (IL_forall₂ (topWin_forall₂ hUA hj hk))

end Dom
end Erdos883
