import Erdos883.MidSoundTOnly

/-!
# Mid-range soundness (F4), part 3: generic glue for the strip and box regimes

* `cell_framed2` : F2's framed Cell Lemma (shape (F)) for every `M ≥ 2` (symmetric `φ`), via
  `cell_bulk2`; F2's `cell_framed` needs `M ≥ 3`. Covers M1's `M = 2` `T`-window of the corner
  strip sub-box.
* `cell_bridge2` : the bridge shape (B) for every `M ≥ 3` (F2: `M ≥ 4`).
* `built_dgood` : for ANY built Hall list `b` (the output of `buildExplicit` / `buildWindows`),
  a certified slack `slackPv K0 b uw e ≥ need` turns a count bound
  `#{λ ≤ v} ≤ q·Mass(v) + #unit(v) + RUNS(v) + q·D + E` plus key domination into
  `(q·need + e + 22 - E)`-goodness of the real list (`dgood_of_keys` + `uniform_scale`).
* `okG_optMax` : what a passing `okG (optMax l)` says.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Asym.Box Erdos883.Mid Erdos883.Cell

/-- **Framed Cell Lemma for `M ≥ 2`** (symmetric `φ`, over `ℚ`). -/
theorem cell_framed2 (G : ℚ → ℚ) (φ : ℚ → ℚ → ℚ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b') (hsym : ∀ a b, φ a b = φ b a)
    {q L w : ℚ} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 2 ≤ M)
    (hML : (M : ℚ) * w ≤ L) (hN1 : 1 ≤ N) (hN : (N : ℚ) ≤ L * q + 1)
    (x : ℕ → ℚ) (hx : ∀ r : ℕ, r < N → G (L - ((N : ℚ) - 1 - r) / q) ≤ x r)
    {p p' e e' : ℚ} (hp : p' ≤ p) (he : e' ≤ e) (v : ℚ) :
    (cntLe ((framedLBs φ p x N e : List ℚ) : Multiset ℚ) v : ℚ) <
      q * w * selCount φ G w M v + runCount φ G w M v + q * (L - M * w) + q * w + 1 +
      ((if φ p' (cellVal G w (ilIdx M 0)) ≤ v then 1 else 0 : ℕ) +
        (if φ (cellVal G w (ilIdx M (M - 1))) e' ≤ v then 1 else 0 : ℕ) : ℕ) ∧
    (∀ lam ∈ framedLBs φ p x N e, ∃ mu ∈ framedLBs φ p' (cellVal G w) M e', mu ≤ lam) := by
  have hw0 : 0 < w := by
    by_contra h
    rw [not_lt] at h
    have : w * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith
  have hb := cell_bulk2 G φ hG hφ hsym hq hw hM hML hN x hx v
  have hdom : ∀ k, k < N - 1 → ∃ i, i < M - 1 ∧ pairLB φ (cellVal G w) M i ≤ pairLB φ x N k := by
    intro k hk
    obtain ⟨mu, hmu, hle⟩ := (cell_bulk2 G φ hG hφ hsym hq hw hM hML hN x hx v).2
      (pairLB φ x N k) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hmu
    exact ⟨i, List.mem_range.1 hi, hle⟩
  have hcnt := hb.1
  rw [cntLe_range_map] at hcnt
  have hML' : ((M : ℚ) - 1) * w ≤ L := by nlinarith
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
    have i1' := (Nat.cast_le (α := ℚ)).mpr i1
    have i2' := (Nat.cast_le (α := ℚ)).mpr i2
    unfold realCount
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

/-- **Bridge Cell Lemma (B) for `M ≥ 3`** (symmetric `φ`, over `ℚ`); F2's `cell_bridge` needs
`M ≥ 4`. Same proof: the primed window of length `L - 1/q` with `M - 1 ≥ 2` cells. -/
theorem cell_bridge2 (G : ℚ → ℚ) (φ : ℚ → ℚ → ℚ) (hG : Monotone G)
    (hφ : ∀ a a' b b', a ≤ a' → b ≤ b' → φ a b ≤ φ a' b') (hsym : ∀ a b, φ a b = φ b a)
    {q L w : ℚ} {M N : ℕ} (hq : 0 < q) (hw : 1 ≤ w * q) (hM : 3 ≤ M)
    (hML : (M : ℚ) * w ≤ L) (hN1 : 2 ≤ N) (hN : (N : ℚ) ≤ L * q + 1)
    (x : ℕ → ℚ) (hx : ∀ r : ℕ, r < N → G (L - ((N : ℚ) - 1 - r) / q) ≤ x r)
    {u rs : ℚ} (hu : rs ≤ u) (v : ℚ) :
    (cntLe ((framedLBs φ u x (N - 1) (x (N - 1)) : List ℚ) : Multiset ℚ) v : ℚ) <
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
  have cM : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have cN : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hML' : ((M - 1 : ℕ) : ℚ) * w ≤ L - 1 / q := by
    rw [cM]; have : ((M : ℚ) - 1) * w = M * w - w := by ring
    linarith
  have hN' : ((N - 1 : ℕ) : ℚ) ≤ (L - 1 / q) * q + 1 := by
    rw [cN, sub_mul, div_mul_cancel₀ _ hq.ne']; linarith
  have hx' : ∀ r : ℕ, r < N - 1 →
      G ((L - 1 / q) - (((N - 1 : ℕ) : ℚ) - 1 - r) / q) ≤ x r := by
    intro r hr
    convert hx r (by omega) using 2
    rw [cN]; field_simp; ring
  have htop : cellVal G w (M - 1) ≤ x (N - 1) := by
    refine le_trans (hG ?_) (hx (N - 1) (by omega))
    rw [cM, cN]
    simp only [sub_self, zero_div, sub_zero]
    nlinarith
  obtain ⟨hcnt, hdom⟩ := cell_framed2 G φ hG hφ hsym hq hw (by omega) hML' (by omega) hN' x hx'
    hu htop v
  refine ⟨?_, hdom⟩
  have e : q * ((L - 1 / q) - ((M - 1 : ℕ) : ℚ) * w) + q * w + 1 =
      q * (L - M * w) + 2 * q * w := by
    rw [cM, mul_sub, mul_sub, mul_div_cancel₀ _ hq.ne']; ring
  linarith

/-! ## Certified slack of any built list ⇒ goodness of a dominated real list -/

/-- Model mass, unit count and runs of a built list at threshold `v`. -/
def bBound (b : Built) (q E : ℚ) (v : ℚ) : ℚ :=
  q * (massBelow b v).1 + ((massBelow b v).2 : ℚ) + (runsAt b v : ℚ) + q * b.D + E

lemma foldl_mass_congr {v v' : ℚ} : ∀ (l : List Item) (acc : ℚ × ℕ),
    (∀ it ∈ l, it.1 ≤ v ↔ it.1 ≤ v') →
    l.foldl (fun acc it => if it.1 ≤ v then (acc.1 + it.2.1, acc.2 + it.2.2) else acc) acc =
    l.foldl (fun acc it => if it.1 ≤ v' then (acc.1 + it.2.1, acc.2 + it.2.2) else acc) acc
  | [], _, _ => rfl
  | a :: l, acc, h => by
    simp only [List.foldl_cons]
    rw [if_congr (h a List.mem_cons_self) rfl rfl]
    exact foldl_mass_congr l _ (fun it hit => h it (List.mem_cons_of_mem _ hit))

/-- `massBelow` only depends on the set of item LBs below the threshold. -/
lemma massBelow_congr (b : Built) {v v' : ℚ} (h : ∀ it ∈ b.items, it.1 ≤ v ↔ it.1 ≤ v') :
    massBelow b v = massBelow b v' :=
  foldl_mass_congr b.items _ h

lemma runsChain_congr {v v' : ℚ} : ∀ (l : List ℚ) (prev : Option ℚ),
    (∀ x ∈ l, x ≤ v ↔ x ≤ v') → (∀ p, prev = some p → (v < p ↔ v' < p)) →
    runsChain v l prev = runsChain v' l prev
  | [], _, _, _ => rfl
  | a :: l, prev, h, hp => by
    simp only [runsChain]
    have ha := h a List.mem_cons_self
    rw [runsChain_congr l (some a) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun p hp' => by
        cases hp'
        constructor
        · intro h1; by_contra h2; push Not at h2; exact absurd (ha.2 h2) (not_le.2 h1)
        · intro h1; by_contra h2; push Not at h2; exact absurd (ha.1 h2) (not_le.2 h1))]
    congr 1
    cases prev with
    | none => simp [ha]
    | some p => simp [ha, hp p rfl]

/-- `runsAt` only depends on the set of item LBs below the threshold. -/
lemma runsAt_congr (b : Built) {v v' : ℚ} (h : ∀ it ∈ b.items, it.1 ≤ v ↔ it.1 ≤ v') :
    runsAt b v = runsAt b v' := by
  rw [runsAt_eq, runsAt_eq]
  have hch : ∀ ch, ∀ x ∈ chainL b ch, x ≤ v ↔ x ≤ v' := by
    intro ch x hx
    rw [chainL_eq] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hy' := (List.perm_insertionSort _ _).mem_iff.1 hy
    unfold chainPairs at hy'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy'
    have hz' := (List.mem_filter.1 hz).1
    obtain ⟨⟨it, tg⟩, hit, hsome⟩ := List.mem_filterMap.1 hz'
    have hmem : it ∈ b.items := (List.of_mem_zip hit).1
    rcases tg with _ | ⟨f, par, pos⟩
    · simp at hsome
    · simp only [Option.some.injEq] at hsome
      subst hsome
      exact h it hmem
  simp only [chains, List.foldl_cons, List.foldl_nil]
  rw [runsChain_congr _ none (hch _) (by simp), runsChain_congr _ none (hch _) (by simp),
    runsChain_congr _ none (hch _) (by simp), runsChain_congr _ none (hch _) (by simp)]

/-- **Certificate ⇒ goodness, for any built list.** `Λ` is a real lower-bound list in `q`-units;
its count at every threshold is bounded by the model's `q·Mass + #unit + RUNS + q·D + E`, and every
real entry dominates some model item. A certified slack `≥ need` (constants `K0`: `C0 = 6`,
`RES = 16`, `τ = 0`; weight `uw` with `q·uw ≥ 1`) gives `(q·need + e + 22 - E)`-goodness of `{q·λ}`. -/
theorem built_dgood (b : Built) {q uw e need E : ℚ} (hq : 0 < q) (hqu : 1 ≤ q * uw) (he : 0 ≤ e)
    (hslack : need ≤ slackPv K0 b uw e) (Λ : Multiset ℚ)
    (hcount : ∀ v, ((Λ.filter (· ≤ v)).card : ℚ) ≤ bBound b q E v)
    (hdom : ∀ lam ∈ Λ, ∃ it ∈ b.items, it.1 ≤ lam) :
    DGood (q * need + e + 22 - E) (Λ.map (q * ·)) := by
  classical
  set K : Finset ℚ := (b.items.map Prod.fst).toFinset with hK
  have hBkey : ∀ v v', (∀ k ∈ K, k ≤ v ↔ k ≤ v') → bBound b q E v = bBound b q E v' := by
    intro v v' h
    have h' : ∀ it ∈ b.items, it.1 ≤ v ↔ it.1 ≤ v' := fun it hit =>
      h _ (List.mem_toFinset.2 (List.mem_map.2 ⟨it, hit, rfl⟩))
    unfold bBound
    rw [massBelow_congr b h', runsAt_congr b h']
  apply dgood_of_keys hq (bBound b q E) hcount
  · intro lam hlam
    apply exists_key_step _ hBkey
    obtain ⟨it, hit, hle⟩ := hdom lam hlam
    exact ⟨it.1, List.mem_toFinset.2 (List.mem_map.2 ⟨it, hit, rfl⟩), hle⟩
  · intro k hk
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
    have h1 := le_trans hslack (slackPv_le K0 b uw e hit)
    simp only [K0, sub_zero] at h1
    unfold bBound
    set Ms := (massBelow b it.1).1
    set Un := ((massBelow b it.1).2 : ℚ)
    set R := (runsAt b it.1 : ℚ)
    have h0 : (0 : ℚ) ≤ Un + R + 22 + e := by positivity
    have h3 := le_mul_of_one_le_right h0 hqu
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    have h4 : q * (it.1 - Ms - Un * uw - (R + 6) * uw - b.D - (e + 16) * uw) =
        q * it.1 - q * Ms - (Un + R + 22 + e) * (q * uw) - q * b.D := by ring
    rw [h4] at h2
    linarith

/-- A passing `okG (optMax l)`: some entry of `l` is `some g` with `g ≥ 0`. -/
theorem okG_optMax {l : List (Option ℚ)} (h : okG (optMax l) = true) :
    ∃ g, some g ∈ l ∧ 0 ≤ g := by
  unfold optMax at h
  have key : ∀ (l : List (Option ℚ)) (acc : Option ℚ),
      okG (l.foldl (fun acc o => match acc, o with
        | none, o => o
        | some a, none => some a
        | some a, some b => some (max a b)) acc) = true →
      (∃ g, acc = some g ∧ 0 ≤ g) ∨ ∃ g, some g ∈ l ∧ 0 ≤ g := by
    intro l
    induction l with
    | nil => intro acc h; left; cases acc with
      | none => simp [okG] at h
      | some g => exact ⟨g, rfl, by simpa [okG] using h⟩
    | cons o l ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with ⟨g, hg, hg0⟩ | ⟨g, hg, hg0⟩
      · rcases acc with _ | a <;> rcases o with _ | c
        · simp at hg
        · simp only at hg; cases hg; exact Or.inr ⟨g, List.mem_cons_self, hg0⟩
        · simp only at hg; cases hg; exact Or.inl ⟨g, rfl, hg0⟩
        · simp only [Option.some.injEq] at hg
          rcases le_total a c with hac | hac
          · rw [max_eq_right hac] at hg; subst hg; exact Or.inr ⟨c, List.mem_cons_self, hg0⟩
          · rw [max_eq_left hac] at hg; subst hg; exact Or.inl ⟨a, rfl, hg0⟩
      · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hg0⟩
  rcases key l none h with ⟨g, hg, _⟩ | h'
  · simp at hg
  · exact h'

end Erdos883.MidSound
