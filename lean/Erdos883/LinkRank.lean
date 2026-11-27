import Erdos883.LinkDefect
import Erdos883.Domination

/-!
# Link (F3), part 3: Domination (manuscript Thm 9.1, R1) at the vertex level — ranks → positions

Every class `V` (`uns n` or `tts n`) is totally ordered by the key `(ρ₅(x), x)` (lexicographic;
ties in `ρ` broken by `x`), so the key-rank `rkρ V x = #{y ∈ V : key y ≤ key x}` is a 1-based
rank in the ascending `ρ`-order: the element of key-rank `R` has value `v_R`, the `R`-th smallest
value (M1's `v^{(n)}_R`).

A *model quantile* `Q` is valid for `V` at scale `q` (`QValid V q Q`) if every vertex of rank
`R ≥ s·q` has `ρ ≥ Q(s)`; this is M1's Lemma `lem:valid`(a) (and P1's Lemma C convention), the
only interface to the model distribution.

Results (all for `S ⊆ V`; `win S K` = the top `K` elements of `S` in ascending key order):
* `rk_top_ge` / `topEl_rk` : `rank(max S) ≥ |S|`; hence `ρ(u*) ≥ Q(κ_lo)` (`topEl_value`).
* `win_rank` (R1 Domination (i)–(ii), Lemma 3.9): entry `i` of `win S K` has rank `≥ c - K + i + 1`
  whenever `c ≤ |S|`.
* `win_rank_forced` (**Lemma X**, R2 B3): for forced vertices `F`, entry `i` of `win (S ∖ F) K`
  has rank `≥ |S| - |F| - K + i + 1`; this is the rank shift `SH ≥ |F|/q`.
* `win_sorted` : `ρ` is nondecreasing along `win S K` (the real window is sorted).
* `win_H1` : **the Cell-Lemma hypothesis (H1)** (top-anchored domination, `AsymSpec.WindowHyp`)
  for the real window `z r = ρ((win (S ∖ F) K)[r])` against `g s = Q(lo + s)`, provided
  `(lo + l)·q ≤ |S| - |F|` (`LinkBox` supplies this for the bridge and `T` windows).
* `card_TA` : `|T_A| = |T| - r`.
-/

namespace Erdos883.Link

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Dom

/-! ## The key order -/

/-- Keys `(ρ, x)` with the lexicographic order (hand-rolled to avoid an unbuilt Mathlib module). -/
structure RK where
  r : ℚ
  x : ℕ
deriving DecidableEq

/-- Lexicographic `≤` on keys. -/
def RK.le (a b : RK) : Prop := a.r < b.r ∨ (a.r = b.r ∧ a.x ≤ b.x)

instance (a b : RK) : Decidable (RK.le a b) := by unfold RK.le; infer_instance

lemma RK.ext' {a b : RK} (h1 : a.r = b.r) (h2 : a.x = b.x) : a = b := by
  cases a; cases b; simp_all

instance : LinearOrder RK where
  le := RK.le
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    unfold RK.le at *
    rcases hab with h | ⟨h1, h2⟩ <;> rcases hbc with h' | ⟨h1', h2'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (by rw [← h1']; exact h)
    · exact Or.inl (by rw [h1]; exact h')
    · exact Or.inr ⟨h1.trans h1', h2.trans h2'⟩
  le_antisymm a b hab hba := by
    unfold RK.le at *
    rcases hab with h | ⟨h1, h2⟩ <;> rcases hba with h' | ⟨h1', h2'⟩
    · exact absurd (h.trans h') (lt_irrefl _)
    · exact absurd h (by rw [h1']; exact lt_irrefl _)
    · exact absurd h' (by rw [h1]; exact lt_irrefl _)
    · exact RK.ext' h1 (le_antisymm h2 h2')
  le_total a b := by
    unfold RK.le
    rcases lt_trichotomy a.r b.r with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.x b.x with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := fun a b => inferInstanceAs (Decidable (RK.le a b))

lemma RK.le_def {a b : RK} : a ≤ b ↔ a.r < b.r ∨ (a.r = b.r ∧ a.x ≤ b.x) := Iff.rfl

/-- The key `(ρ₅ x, x)`. -/
def key (x : ℕ) : RK := ⟨rho5 x, x⟩

lemma key_inj : Function.Injective key := fun x y h => by
  have := congrArg RK.x h
  simpa [key] using this

/-- `key` as an embedding. -/
def keyE : ℕ ↪ RK := ⟨key, key_inj⟩

lemma keyE_apply (x : ℕ) : keyE x = key x := rfl

/-- Decoding a key. -/
def unkey (k : RK) : ℕ := k.x

@[simp] lemma unkey_key (x : ℕ) : unkey (key x) = x := rfl

lemma rho_le_of_key_le {x y : ℕ} (h : key x ≤ key y) : rho5 x ≤ rho5 y := by
  rcases RK.le_def.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

lemma key_le_of_rho_lt {x y : ℕ} (h : rho5 x < rho5 y) : key x ≤ key y :=
  RK.le_def.2 (Or.inl h)

/-- Key-rank of `x` in the class `V`. -/
def rkρ (V : Finset ℕ) (x : ℕ) : ℕ := rk (V.map keyE) (key x)

lemma rkρ_eq (V : Finset ℕ) (x : ℕ) : rkρ V x = #(V.filter fun y => key y ≤ key x) := by
  unfold rkρ rk
  rw [filter_map, card_map]
  rfl

/-- **Validity of a model quantile** (M1 `lem:valid`(a)): every vertex of `V` of rank `≥ s·q`
has `ρ ≥ Q s`. -/
def QValid (V : Finset ℕ) (q : ℚ) (Q : ℚ → ℚ) : Prop :=
  ∀ x ∈ V, ∀ s : ℚ, s * q ≤ (rkρ V x : ℚ) → Q s ≤ rho5 x

/-! ## Top element -/

/-- The top element (largest key) of a nonempty `S`. -/
noncomputable def topEl (S : Finset ℕ) (h : S.Nonempty) : ℕ :=
  unkey ((S.map keyE).max' (h.map))

lemma topEl_key (S : Finset ℕ) (h : S.Nonempty) :
    key (topEl S h) = (S.map keyE).max' h.map := by
  obtain ⟨x, hx, hxk⟩ := mem_map.1 ((S.map keyE).max'_mem h.map)
  unfold topEl
  rw [← hxk, keyE_apply, unkey_key]

lemma topEl_mem (S : Finset ℕ) (h : S.Nonempty) : topEl S h ∈ S := by
  obtain ⟨x, hx, hxk⟩ := mem_map.1 ((S.map keyE).max'_mem h.map)
  unfold topEl
  rw [← hxk, keyE_apply, unkey_key]; exact hx

lemma key_le_topEl {S : Finset ℕ} (h : S.Nonempty) {x : ℕ} (hx : x ∈ S) :
    key x ≤ key (topEl S h) := by
  rw [topEl_key]
  exact (S.map keyE).le_max' _ (mem_map_of_mem keyE hx)

lemma rho_le_topEl {S : Finset ℕ} (h : S.Nonempty) {x : ℕ} (hx : x ∈ S) :
    rho5 x ≤ rho5 (topEl S h) := rho_le_of_key_le (key_le_topEl h hx)

/-- `rank(max S) ≥ |S|`, e.g. `rank(u*) ≥ k`. -/
theorem topEl_rk {S V : Finset ℕ} (hSV : S ⊆ V) (h : S.Nonempty) :
    S.card ≤ rkρ V (topEl S h) := by
  unfold rkρ
  rw [topEl_key]
  have hsub : S.map keyE ⊆ V.map keyE := map_subset_map.2 hSV
  have := rk_max'_ge hsub (h.map (f := keyE))
  rwa [card_map] at this

/-- **Value of `u*`**: `ρ(u*) ≥ Q(κ_lo)` when `κ_lo·q ≤ |S|`. -/
theorem topEl_value {S V : Finset ℕ} (hSV : S ⊆ V) (h : S.Nonempty) {q kl : ℚ}
    {Q : ℚ → ℚ} (hQ : QValid V q Q) (hk : kl * q ≤ S.card) : Q kl ≤ rho5 (topEl S h) :=
  hQ _ (hSV (topEl_mem S h)) kl (hk.trans (by exact_mod_cast topEl_rk hSV h))

/-! ## Top windows -/

/-- The top `K` elements of `S`, in ascending key order. -/
noncomputable def win (S : Finset ℕ) (K : ℕ) : List ℕ := (topWin (S.map keyE) K).map unkey

lemma win_map_key (S : Finset ℕ) (K : ℕ) : (win S K).map key = topWin (S.map keyE) K := by
  unfold win
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (topWin (S.map keyE) K)]
  apply List.map_congr_left
  intro k hk
  obtain ⟨x, _, rfl⟩ := mem_map.1 (topWin_subset _ _ hk)
  simp [keyE_apply]

@[simp] lemma length_win (S : Finset ℕ) {K : ℕ} (hK : K ≤ S.card) : (win S K).length = K := by
  unfold win; rw [List.length_map, length_topWin _ (by rwa [card_map])]

lemma key_win (S : Finset ℕ) (K : ℕ) (i : ℕ) (hi : i < (win S K).length) :
    key ((win S K)[i]) = (topWin (S.map keyE) K)[i]'(by
      rw [← win_map_key, List.length_map]; exact hi) := by
  have := congrArg (fun l => l[i]?) (win_map_key S K)
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by
    rw [← win_map_key, List.length_map]; exact hi)] at this
  simpa using this

lemma win_mem {S : Finset ℕ} {K : ℕ} {x : ℕ} (hx : x ∈ win S K) : x ∈ S := by
  unfold win at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy, rfl⟩ := mem_map.1 (topWin_subset _ _ hk)
  simpa [keyE_apply] using hy

lemma win_getElem_mem {S : Finset ℕ} {K : ℕ} (i : ℕ) (hi : i < (win S K).length) :
    (win S K)[i] ∈ S := win_mem (List.getElem_mem hi)

lemma win_key_lt (S : Finset ℕ) (K : ℕ) {i j : ℕ} (hij : i < j) (hj : j < (win S K).length) :
    key ((win S K)[i]) < key ((win S K)[j]) := by
  rw [key_win, key_win]
  exact List.pairwise_iff_getElem.mp (topWin_pairwise_lt (S.map keyE) K) i j _ _ hij

lemma win_nodup (S : Finset ℕ) (K : ℕ) : (win S K).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have := win_key_lt S K hij hj
  rw [e] at this
  exact lt_irrefl _ this

/-- **Sortedness**: `ρ` is nondecreasing along the window. -/
theorem win_sorted (S : Finset ℕ) (K : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < (win S K).length) :
    rho5 ((win S K)[i]) ≤ rho5 ((win S K)[j]) := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact le_rfl
  · exact rho_le_of_key_le (win_key_lt S K h hj).le

/-- **Rank domination for the top window** (R1 Domination (i)–(ii)): if `c ≤ |S|`, `K ≤ |S|`,
entry `i` of `win S K` has key-rank `≥ c - K + i + 1` in `V ⊇ S`. -/
theorem win_rank {S V : Finset ℕ} (hSV : S ⊆ V) {K c : ℕ} (hK : K ≤ S.card) (hc : c ≤ S.card)
    (i : ℕ) (hi : i < (win S K).length) :
    c - K + i + 1 ≤ rkρ V ((win S K)[i]) := by
  unfold rkρ
  rw [key_win]
  exact topWin_rank_domination (map_subset_map.2 hSV) (by rwa [card_map])
    (by rwa [card_map]) i _

lemma card_sdiff_ge (S F : Finset ℕ) : (S.card : ℚ) - F.card ≤ (S \ F).card := by
  have h1 := card_sdiff_add_card_inter S F
  have h2 := card_le_card (inter_subset_right (s₁ := S) (s₂ := F))
  have : S.card ≤ (S \ F).card + F.card := by omega
  have : (S.card : ℚ) ≤ (S \ F).card + F.card := by exact_mod_cast this
  linarith

/-- **Lemma X** (forced vertices, R2 B3) in rank form: entry `i` of the top window of `S ∖ F` has
rank `≥ |S ∖ F| - K + i + 1 ≥ |S| - |F| - K + i + 1` (`card_sdiff_ge`): removing a forced set `F`
shifts ranks by at most `|F|`. -/
theorem win_rank_forced {S V F : Finset ℕ} (hSV : S ⊆ V) {K : ℕ} (hK : K ≤ (S \ F).card)
    (i : ℕ) (hi : i < (win (S \ F) K).length) :
    ((S.card : ℚ) - F.card - K + i + 1) ≤ rkρ V ((win (S \ F) K)[i]) := by
  have h := win_rank (sdiff_subset.trans hSV) hK le_rfl i hi
  have h' : (((S \ F).card - K + i + 1 : ℕ) : ℚ) ≤ rkρ V ((win (S \ F) K)[i]) := by
    exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hK] at h'
  have := card_sdiff_ge S F
  push_cast at h'
  linarith

/-- **Cell-Lemma hypothesis (H1) for a real window.** With `g s = Q(lo + s)`, the real window
`z r = ρ((win (S ∖ F) K)[r])` satisfies `g(l - (K-1-r)/q) ≤ z r` for every `r < K`, provided
`(lo + l)·q ≤ |S| - |F|`. -/
theorem win_H1 {S V F : Finset ℕ} (hSV : S ⊆ V) {K : ℕ} (hK : K ≤ (S \ F).card)
    {q lo l : ℚ} {Q : ℚ → ℚ} (hQ : QValid V q Q) (hq : 0 < q)
    (hpos : (lo + l) * q ≤ (S.card : ℚ) - F.card) (r : ℕ) (hr : r < K) :
    Q (lo + (l - ((K - 1 - r : ℕ) : ℚ) / q)) ≤
      rho5 ((win (S \ F) K)[r]'(by rw [length_win _ hK]; exact hr)) := by
  have hlen : r < (win (S \ F) K).length := by rw [length_win _ hK]; exact hr
  have hrk := win_rank_forced hSV hK r hlen
  refine hQ _ (sdiff_subset.trans hSV (win_getElem_mem r hlen)) _ ?_
  have e : (((K - 1 - r : ℕ) : ℚ)) = (K : ℚ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [e, add_mul, sub_mul, div_mul_cancel₀ _ hq.ne']
  linarith

/-- The real window as a function `ℕ → ℚ` (the `z` of `AsymSpec.WindowHyp`). -/
noncomputable def zwin (S : Finset ℕ) (K : ℕ) (r : ℕ) : ℚ := rho5 ((win S K).getD r 0)

lemma zwin_eq {S : Finset ℕ} {K : ℕ} (r : ℕ) (hr : r < (win S K).length) :
    zwin S K r = rho5 ((win S K)[r]) := by
  unfold zwin; rw [List.getD_eq_getElem _ _ hr]

/-- `WindowHyp`'s sortedness clause for `zwin`. -/
theorem zwin_sorted (S : Finset ℕ) {K : ℕ} (hK : K ≤ S.card) :
    ∀ i j, i ≤ j → j < K → zwin S K i ≤ zwin S K j := by
  intro i j hij hj
  have hj' : j < (win S K).length := by rw [length_win _ hK]; exact hj
  rw [zwin_eq i (by omega), zwin_eq j hj']
  exact win_sorted S K hij hj'

/-- `WindowHyp`'s (H1) clause for `zwin`, with `g s = Q(lo + s)`. -/
theorem zwin_H1 {S V F : Finset ℕ} (hSV : S ⊆ V) {K : ℕ} (hK : K ≤ (S \ F).card)
    {q lo l : ℚ} {Q : ℚ → ℚ} (hQ : QValid V q Q) (hq : 0 < q)
    (hpos : (lo + l) * q ≤ (S.card : ℚ) - F.card) :
    ∀ r < K, (fun s => Q (lo + s)) (l - ((K - 1 - r : ℕ) : ℚ) / q) ≤ zwin (S \ F) K r := by
  intro r hr
  rw [zwin_eq r (by rw [length_win _ hK]; exact hr)]
  exact win_H1 hSV hK hQ hq hpos r hr

/-- The window's elements lie in `S ∖ F` and are distinct. -/
theorem win_props (S F : Finset ℕ) (K : ℕ) :
    (∀ y ∈ win (S \ F) K, y ∈ S ∧ y ∉ F) ∧ (win (S \ F) K).Nodup :=
  ⟨fun _ hx => mem_sdiff.1 (win_mem hx), win_nodup _ _⟩

/-! ## `T_A` -/

/-- `|T_A| = |T| - r`. -/
theorem card_TA (n : ℕ) (A : Finset ℕ) : (tts n ∩ A).card + Rr n A = (tts n).card := by
  unfold Rr
  have := card_sdiff_add_card_inter (tts n) A
  omega

end Erdos883.Link
