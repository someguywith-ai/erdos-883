import Erdos883.CellLemma

/-!
# Cell Lemma: path shapes, end pairs, and the conversion to Lemma G  (F2)

`CellLemma.lean` bounds the interior pairs of one interleaved window. Here:

* `first_dom`, `last_dom` : the end entries of the real interleave dominate those of the model
  interleave (`last_dom` is U3 Step 5 / the last-element lemma for top-anchored lists; uses (H0)).
* `framedLBs φ p x N e` : the pair lower bounds of the path `[p] ++ IL(x) ++ [e]` (the `T`-block
  shape (F) with partner `p` and bridge end `e`, and the UU `t = 0` bridge `[y] ++ IL ++ [u*]`).
  `cell_framed` : count bound + domination for this shape (allowance `q(L - M w) + q w + 1`).
* `cell_bridge` : the bridge shape (B) `[u*] ++ IL(x₀ … x_{N-2}) ++ [x_{N-1}]` against the model
  `[rs] ++ IL(c₀ … c_{M-2}) ++ [c_{M-1}]` (allowance `q(L - M w) + 2 q w`, no `+1`).
* `framedLBs_reverse` : the reversed orientation is the framed shape for `flip φ`.
* `dgood_of_count`, `dgood_of_keys` : how a per-threshold count bound plus a certificate
  inequality at the model keys gives `DGood` (the hypothesis of the Shift Lemma / Lemma G).
* `uniform_scale` : P1's Uniform Lemma, arithmetic core (`u ≥ 1/q`, nonnegative `u`-coefficients).
-/

set_option linter.unusedSectionVars false

namespace Erdos883
namespace Cell

open Finset

variable {𝕜 β γ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Preorder β] [LinearOrder γ]

/-! ## End pairs -/

/-- The first (heaviest) entry of the real interleave dominates that of the model interleave. -/
theorem first_dom (G : 𝕜 → β) (hG : Monotone G) {q L w : 𝕜} {M N : ℕ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hML : ((M : 𝕜) - 1) * w ≤ L)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : 𝕜) - 1 - r) / q) ≤ x r) :
    cellVal G w (ilIdx M 0) ≤ x (ilIdx N 0) := by
  have e1 : ilIdx M 0 = M - 1 := by unfold ilIdx; simp
  have e2 : ilIdx N 0 = N - 1 := by unfold ilIdx; simp
  rw [e1, e2]
  refine le_trans (hG ?_) (hx (N - 1) (by omega))
  have c1 : ((M - 1 : ℕ) : 𝕜) = (M : 𝕜) - 1 := by rw [Nat.cast_sub hM]; simp
  have c2 : ((N - 1 : ℕ) : 𝕜) = (N : 𝕜) - 1 := by rw [Nat.cast_sub hN]; simp
  rw [c1, c2]
  simp only [sub_self, zero_div, sub_zero]
  exact hML

/-- **Last-element lemma, top-anchored form** (U3 Step 5): the last entry of the real interleave
dominates the last entry of the model interleave. Needs (H0) `w q ≥ 1` and (H2). -/
theorem last_dom (G : 𝕜 → β) (hG : Monotone G) {q L w : 𝕜} {M N : ℕ} (hq : 0 < q)
    (hw : 1 ≤ w * q) (hM : 1 ≤ M) (hN : 1 ≤ N) (hML : (M : 𝕜) * w ≤ L)
    (hN2 : (N : 𝕜) ≤ L * q + 1)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : 𝕜) - 1 - r) / q) ≤ x r) :
    cellVal G w (ilIdx M (M - 1)) ≤ x (ilIdx N (N - 1)) := by
  rw [ilIdx_last (by omega), ilIdx_last (by omega)]
  refine le_trans (hG ?_) (hx _ (by omega))
  have hw0 : 0 < w := by
    by_contra h
    rw [not_lt] at h
    have : w * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have c2 : (((N + 1) / 2 - 1 : ℕ) : 𝕜) + (N / 2 : ℕ) + 1 = N := by
    exact_mod_cast (show (N + 1) / 2 - 1 + N / 2 + 1 = N by omega)
  have hn : 2 * ((N / 2 : ℕ) : 𝕜) ≤ N := by exact_mod_cast (show 2 * (N / 2) ≤ N by omega)
  have hm : 2 * (((M + 1) / 2 - 1 : ℕ) : 𝕜) ≤ (M : 𝕜) - 1 := by
    have : ((2 * ((M + 1) / 2 - 1) + 1 : ℕ) : 𝕜) ≤ (M : 𝕜) := by
      exact_mod_cast (show 2 * ((M + 1) / 2 - 1) + 1 ≤ M by omega)
    push_cast at this; linarith
  have e : L - ((N : 𝕜) - 1 - (((N + 1) / 2 - 1 : ℕ) : 𝕜)) / q = L - ((N / 2 : ℕ) : 𝕜) / q := by
    congr 2; linarith
  rw [e]
  have h1 : 2 * (((N / 2 : ℕ) : 𝕜) / q) ≤ L + 1 / q := by
    rw [mul_div_assoc', div_le_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']; linarith
  have h2 : 2 * ((((M + 1) / 2 - 1 : ℕ) : 𝕜) * w) ≤ ((M : 𝕜) - 1) * w := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm hw0.le
  have h3 : 1 / q ≤ w := by rw [div_le_iff₀ hq]; exact hw
  have e2 : ((M : 𝕜) - 1) * w = M * w - w := by ring
  linarith

/-! ## Framed windows -/

/-- Pair lower bounds of the path `[p] ++ IL(x₀ … x_{N-1}) ++ [e]`. -/
def framedLBs (φ : β → β → γ) (p : β) (x : ℕ → β) (N : ℕ) (e : β) : List γ :=
  φ p (x (ilIdx N 0)) :: ((List.range (N - 1)).map (pairLB φ x N) ++ [φ (x (ilIdx N (N - 1))) e])

/-- Number of entries `≤ v` of a multiset (the Hall count at threshold `v`). -/
def cntLe (Λ : Multiset γ) (v : γ) : ℕ := (Λ.filter (· ≤ v)).card

lemma cntLe_add (Λ Λ' : Multiset γ) (v : γ) : cntLe (Λ + Λ') v = cntLe Λ v + cntLe Λ' v := by
  simp [cntLe, Multiset.filter_add]

lemma cntLe_range_map (f : ℕ → γ) (n : ℕ) (v : γ) :
    cntLe (((List.range n).map f : List γ) : Multiset γ) v = ((range n).filter (fun k => f k ≤ v)).card := by
  unfold cntLe
  rw [← Multiset.map_coe, Multiset.filter_map, Multiset.card_map]
  rfl

lemma cntLe_framed (φ : β → β → γ) (p : β) (x : ℕ → β) (N : ℕ) (e : β) (v : γ) :
    cntLe ((framedLBs φ p x N e : List γ) : Multiset γ) v =
      (if φ p (x (ilIdx N 0)) ≤ v then 1 else 0) + realCount φ x N v +
        (if φ (x (ilIdx N (N - 1))) e ≤ v then 1 else 0) := by
  unfold framedLBs
  rw [← Multiset.cons_coe, ← Multiset.coe_add]
  have h1 : cntLe (φ p (x (ilIdx N 0)) ::ₘ (((List.range (N - 1)).map (pairLB φ x N) : List γ) +
      ([φ (x (ilIdx N (N - 1))) e] : List γ) : Multiset γ)) v =
      cntLe (((List.range (N - 1)).map (pairLB φ x N) : List γ) +
        ([φ (x (ilIdx N (N - 1))) e] : List γ) : Multiset γ) v +
        (if φ p (x (ilIdx N 0)) ≤ v then 1 else 0) := by
    unfold cntLe
    rw [Multiset.filter_cons]
    split_ifs <;> simp
  rw [h1, cntLe_add, cntLe_range_map]
  unfold realCount cntLe
  simp only [Multiset.coe_singleton, Multiset.filter_singleton]
  split_ifs <;> simp <;> omega

/-- **Cell Lemma, bulk shape (L)** (an interleave with no frames: the bulk model and the
small-κ `T`-only list `build_tonly`). -/
theorem cell_bulk (G : 𝕜 → β) (φ : β → β → γ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b')
    {q L w : 𝕜} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 3 ≤ M)
    (hML : (M : 𝕜) * w ≤ L) (hN : (N : 𝕜) ≤ L * q + 1) (hArch : ∃ n : ℕ, L * q < n)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : 𝕜) - 1 - r) / q) ≤ x r) (v : γ) :
    (cntLe (((List.range (N - 1)).map (pairLB φ x N) : List γ) : Multiset γ) v : 𝕜) <
      q * w * selCount φ G w M v + runCount φ G w M v + q * (L - M * w) + q * w + 1 ∧
    (∀ lam ∈ (List.range (N - 1)).map (pairLB φ x N),
      ∃ mu ∈ (List.range (M - 1)).map (pairLB φ (cellVal G w) M), mu ≤ lam) := by
  obtain ⟨hcnt, hdom⟩ := cell_window G φ hG hφ hq hw hM hML hN hArch x hx v
  refine ⟨by rw [cntLe_range_map]; exact hcnt, fun lam hlam => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hlam
  obtain ⟨i, hi, hle⟩ := hdom k (List.mem_range.mp hk)
  exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hle⟩

/-- **Cell Lemma, framed shape (F)** (`T`-block `[p] ++ IL(z) ++ [bend]`, either orientation via
`framedLBs_reverse`; UU `t = 0` bridge `[y] ++ IL(z) ++ [u*]`). Real frames dominate the model
frames (`p' ≤ p`, `e' ≤ e`). Count bound with the model's two end items counted separately, and
every real entry dominates some model entry. -/
theorem cell_framed (G : 𝕜 → β) (φ : β → β → γ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b')
    {q L w : 𝕜} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 3 ≤ M)
    (hML : (M : 𝕜) * w ≤ L) (hN1 : 1 ≤ N) (hN : (N : 𝕜) ≤ L * q + 1)
    (hArch : ∃ n : ℕ, L * q < n)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : 𝕜) - 1 - r) / q) ≤ x r)
    {p p' e e' : β} (hp : p' ≤ p) (he : e' ≤ e) (v : γ) :
    (cntLe ((framedLBs φ p x N e : List γ) : Multiset γ) v : 𝕜) <
      q * w * selCount φ G w M v + runCount φ G w M v + q * (L - M * w) + q * w + 1 +
      ((if φ p' (cellVal G w (ilIdx M 0)) ≤ v then 1 else 0 : ℕ) +
        (if φ (cellVal G w (ilIdx M (M - 1))) e' ≤ v then 1 else 0 : ℕ) : ℕ) ∧
    (∀ lam ∈ framedLBs φ p x N e, ∃ mu ∈ framedLBs φ p' (cellVal G w) M e', mu ≤ lam) := by
  have hw0 : 0 < w := by
    by_contra h
    rw [not_lt] at h
    have : w * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  obtain ⟨hcnt, hdom⟩ := cell_window G φ hG hφ hq hw hM hML hN hArch x hx v
  have hML' : ((M : 𝕜) - 1) * w ≤ L := by nlinarith
  have hf := first_dom G hG (q := q) (by omega) hN1 hML' x hx
  have hl := last_dom G hG hq hw (by omega) hN1 hML hN x hx
  have hfirst : φ p' (cellVal G w (ilIdx M 0)) ≤ φ p (x (ilIdx N 0)) := hφ _ _ _ _ hp hf
  have hlast : φ (cellVal G w (ilIdx M (M - 1))) e' ≤ φ (x (ilIdx N (N - 1))) e :=
    hφ _ _ _ _ hl he
  constructor
  · rw [cntLe_framed]
    have i1 : (if φ p (x (ilIdx N 0)) ≤ v then 1 else 0 : ℕ) ≤
        (if φ p' (cellVal G w (ilIdx M 0)) ≤ v then 1 else 0 : ℕ) := by
      split_ifs with h1 h2 <;> try simp
      exact h2 (le_trans hfirst h1)
    have i2 : (if φ (x (ilIdx N (N - 1))) e ≤ v then 1 else 0 : ℕ) ≤
        (if φ (cellVal G w (ilIdx M (M - 1))) e' ≤ v then 1 else 0 : ℕ) := by
      split_ifs with h1 h2 <;> try simp
      exact h2 (le_trans hlast h1)
    have i1' := (Nat.cast_le (α := 𝕜)).mpr i1
    have i2' := (Nat.cast_le (α := 𝕜)).mpr i2
    push_cast at i1' i2' ⊢
    linarith
  · intro lam hlam
    unfold framedLBs at hlam ⊢
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hlam
    rcases hlam with rfl | ⟨k, hk, rfl⟩ | rfl | h
    · exact ⟨_, List.mem_cons_self, hfirst⟩
    · obtain ⟨i, hi, hle⟩ := hdom k hk
      refine ⟨pairLB φ (cellVal G w) M i, ?_, hle⟩
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · refine ⟨_, ?_, hlast⟩
      simp
    · simp at h

/-- **Cell Lemma, bridge shape (B)**: real path `[u] ++ IL(x₀ … x_{N-2}) ++ [x_{N-1}]` (the
`N`-element bridge window, top element kept at the end), model path
`[rs] ++ IL(c₀ … c_{M-2}) ++ [c_{M-1}]` (`M` cells; `rs ≤ u`). Allowance `q (L - M w) + 2 q w`
(i.e. `2 w` per bridge window, U3's `D = 2w` and no `+1`). -/
theorem cell_bridge (G : 𝕜 → β) (φ : β → β → γ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b')
    {q L w : 𝕜} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 4 ≤ M)
    (hML : (M : 𝕜) * w ≤ L) (hN1 : 2 ≤ N) (hN : (N : 𝕜) ≤ L * q + 1)
    (hArch : ∃ n : ℕ, L * q < n)
    (x : ℕ → β) (hx : ∀ r : ℕ, r < N → G (L - ((N : 𝕜) - 1 - r) / q) ≤ x r)
    {u rs : β} (hu : rs ≤ u) (v : γ) :
    (cntLe ((framedLBs φ u x (N - 1) (x (N - 1)) : List γ) : Multiset γ) v : 𝕜) <
      q * w * selCount φ G w (M - 1) v + runCount φ G w (M - 1) v + q * (L - M * w) + 2 * q * w +
      ((if φ rs (cellVal G w (ilIdx (M - 1) 0)) ≤ v then 1 else 0 : ℕ) +
        (if φ (cellVal G w (ilIdx (M - 1) (M - 1 - 1))) (cellVal G w (M - 1)) ≤ v
          then 1 else 0 : ℕ) : ℕ) ∧
    (∀ lam ∈ framedLBs φ u x (N - 1) (x (N - 1)),
      ∃ mu ∈ framedLBs φ rs (cellVal G w) (M - 1) (cellVal G w (M - 1)), mu ≤ lam) := by
  have hw0 : 0 < w := by
    by_contra h
    rw [not_lt] at h
    have : w * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have h1q : 1 / q ≤ w := by rw [div_le_iff₀ hq]; exact hw
  have cM : ((M - 1 : ℕ) : 𝕜) = (M : 𝕜) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have cN : ((N - 1 : ℕ) : 𝕜) = (N : 𝕜) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  -- the primed window: length `L - 1/q`, `M - 1` cells, `N - 1` real values
  have hML' : ((M - 1 : ℕ) : 𝕜) * w ≤ L - 1 / q := by
    rw [cM]; have : ((M : 𝕜) - 1) * w = M * w - w := by ring
    linarith
  have hN' : ((N - 1 : ℕ) : 𝕜) ≤ (L - 1 / q) * q + 1 := by
    rw [cN, sub_mul, div_mul_cancel₀ _ hq.ne']; linarith
  have hArch' : ∃ n : ℕ, (L - 1 / q) * q < n := by
    obtain ⟨n, hn⟩ := hArch
    refine ⟨n, ?_⟩
    rw [sub_mul, div_mul_cancel₀ _ hq.ne']; linarith
  have hx' : ∀ r : ℕ, r < N - 1 →
      G ((L - 1 / q) - (((N - 1 : ℕ) : 𝕜) - 1 - r) / q) ≤ x r := by
    intro r hr
    convert hx r (by omega) using 2
    rw [cN]; field_simp; ring
  have htop : cellVal G w (M - 1) ≤ x (N - 1) := by
    refine le_trans (hG ?_) (hx (N - 1) (by omega))
    rw [cM, cN]
    simp only [sub_self, zero_div, sub_zero]
    nlinarith
  obtain ⟨hcnt, hdom⟩ := cell_framed G φ hG hφ hq hw (by omega) hML' (by omega) hN' hArch' x hx'
    hu htop v
  refine ⟨?_, hdom⟩
  have e : q * ((L - 1 / q) - ((M - 1 : ℕ) : 𝕜) * w) + q * w + 1 = q * (L - M * w) + 2 * q * w := by
    rw [cM, mul_sub, mul_sub, mul_div_cancel₀ _ hq.ne']; ring
  linarith

/-! ## Orientation -/

/-- `flip φ` is monotone when `φ` is. -/
lemma flip_mono {φ : β → β → γ} (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b') :
    ∀ a a' b b', a ≤ a' → b ≤ b' → flip φ a b ≤ flip φ a' b' :=
  fun a a' b b' h1 h2 => hφ b b' a a' h2 h1

/-- **Reversed orientation.** The path `[p] ++ reverse(IL x) ++ [e]` (`T`-block with
`orient = true`) has the pairs `(p, x_last)`, `(x_{ilIdx (k+1)}, x_{ilIdx k})` (`k < N - 1`) and
`(x_top, e)`; as a multiset of bounds this is exactly `framedLBs (flip φ) e x N p`
(first entry `flip φ e x_top = φ x_top e`, last entry `flip φ x_last p = φ p x_last`).
So `cell_framed` applied to `flip φ` (monotone by `flip_mono`; for the symmetric product bounds of
the certificate `flip φ = φ`) covers the reversed orientation, with `p, e` swapped. -/
lemma framedLBs_flip (φ : β → β → γ) (p e : β) (x : ℕ → β) (N : ℕ) :
    framedLBs (flip φ) e x N p =
      φ (x (ilIdx N 0)) e :: ((List.range (N - 1)).map
        (fun k => φ (x (ilIdx N (k + 1))) (x (ilIdx N k))) ++ [φ p (x (ilIdx N (N - 1)))]) := rfl

/-! ## From count bounds to `DGood` -/

section Good

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Per-element form: if every real lower bound `lam` (in `q`-units) has at most `q·lam - Δ`
entries `≤ lam`, the scaled list `{q·lam}` is `Δ`-good. -/
theorem dgood_of_count {Λ : Multiset α} {q Δ : α}
    (h : ∀ lam ∈ Λ, ((Λ.filter (· ≤ lam)).card : α) + Δ ≤ q * lam) :
    DGood Δ (Λ.map (q * ·)) := by
  classical
  intro i
  rw [Multiset.filter_map, Multiset.card_map]
  set F := Λ.filter ((· < (i : α) + 1 + Δ) ∘ (q * ·)) with hF
  rcases Multiset.empty_or_exists_mem F with h0 | ⟨a, ha⟩
  · rw [h0]; simp
  · -- the largest element of `F`
    obtain ⟨m, hm, hmax⟩ : ∃ m ∈ F, ∀ b ∈ F, b ≤ m := by
      have hne : F.toFinset.Nonempty := ⟨a, Multiset.mem_toFinset.mpr ha⟩
      refine ⟨F.toFinset.max' hne, Multiset.mem_toFinset.mp (F.toFinset.max'_mem hne),
        fun b hb => F.toFinset.le_max' b (Multiset.mem_toFinset.mpr hb)⟩
    have hmΛ : m ∈ Λ := Multiset.mem_of_mem_filter hm
    have hmlt : q * m < (i : α) + 1 + Δ := by
      have := (Multiset.mem_filter.mp hm).2
      simpa using this
    have hsub : F ≤ Λ.filter (· ≤ m) := by
      rw [hF]
      apply Multiset.le_filter.mpr
      refine ⟨Multiset.filter_le _ _, fun b hb => hmax b ?_⟩
      rw [hF]; exact hb
    have h1 := h m hmΛ
    have h2 : (F.card : α) ≤ ((Λ.filter (· ≤ m)).card : α) := by
      exact_mod_cast Multiset.card_le_card hsub
    have h3 : (F.card : α) < (i : α) + 1 := by linarith
    have : F.card < i + 1 := by exact_mod_cast h3
    omega

/-- **Keys form** (how the certificate is used). `K` is the set of model lower bounds (keys).
Every real bound dominates some key; the count bound `B` at a real threshold `lam` is at most its
value at some key `k ≤ lam` (the model counts only change at keys); and the certificate gives
`B k + Δ ≤ q k` at every key. Then `{q·lam}` is `Δ`-good. -/
theorem dgood_of_keys {Λ : Multiset α} {K : Finset α} {q Δ : α} (hq : 0 < q) (B : α → α)
    (hcount : ∀ v, ((Λ.filter (· ≤ v)).card : α) ≤ B v)
    (hstep : ∀ lam ∈ Λ, ∃ k ∈ K, k ≤ lam ∧ B lam ≤ B k)
    (hcert : ∀ k ∈ K, B k + Δ ≤ q * k) :
    DGood Δ (Λ.map (q * ·)) := by
  refine dgood_of_count fun lam hlam => ?_
  obtain ⟨k, hk, hkl, hB⟩ := hstep lam hlam
  have := hcert k hk
  have : q * k ≤ q * lam := mul_le_mul_of_nonneg_left hkl hq.le
  linarith [hcount lam]

/-- The step condition of `dgood_of_keys` for a bound that depends on the threshold only through
the set of keys below it: take the largest key `≤ lam`. -/
theorem exists_key_step {K : Finset α} (B : α → α)
    (hB : ∀ v v', (∀ k ∈ K, k ≤ v ↔ k ≤ v') → B v = B v') {lam : α}
    (hdom : ∃ k ∈ K, k ≤ lam) : ∃ k ∈ K, k ≤ lam ∧ B lam ≤ B k := by
  classical
  obtain ⟨k0, hk0, hk0l⟩ := hdom
  have hne : (K.filter (· ≤ lam)).Nonempty := ⟨k0, mem_filter.mpr ⟨hk0, hk0l⟩⟩
  set k := (K.filter (· ≤ lam)).max' hne
  have hk : k ∈ K.filter (· ≤ lam) := max'_mem _ hne
  rw [mem_filter] at hk
  refine ⟨k, hk.1, hk.2, le_of_eq (hB lam k fun k' hk' => ⟨fun h => ?_, fun h => le_trans h hk.2⟩)⟩
  exact le_max' _ k' (mem_filter.mpr ⟨hk', h⟩)

/-- **Uniform Lemma, arithmetic core** (P1, manuscript `lem:uniform`; M1 "one evaluation covers
the interval"): a slack certified with weight `u ≥ 1/q` (`q u ≥ 1`) and a nonnegative total
`u`-coefficient `C` gives the demand-unit inequality at `q`. -/
theorem uniform_scale {k mass D C u q : α} (hq : 0 < q) (hqu : 1 ≤ q * u) (hC : 0 ≤ C)
    (hslack : 0 ≤ k - mass - C * u - D) : q * mass + q * D + C ≤ q * k := by
  have h1 : 0 ≤ q * (k - mass - C * u - D) := mul_nonneg hq.le hslack
  have h2 : C ≤ C * (q * u) := le_mul_of_one_le_right hC hqu
  nlinarith

end Good

end Cell
end Erdos883
