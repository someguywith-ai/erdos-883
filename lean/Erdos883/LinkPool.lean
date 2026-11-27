import Erdos883.AsymSpec

/-!
# Link (F3), part 1: pool counts for the demands of a real instance

Manuscript Lemma 8.1 ("Pool counts", `lem:pool`) and the two displayed consequences after it,
stated directly for the candidate sets of `Assembly.demand`:

* an `E`-demand (connector / pad) with odd sockets `a, b`:
  `#{x ∈ A ∩ E : gcd(x,ab)=1} ≥ 2q ρ(a)ρ(b) - D_E - (2/3) 2^ω`        (`conn_pool`);
* a link with unit sockets `a, b` and block `blk ⊆ T`:
  `#{x ∈ A, x even or x ∈ T∖blk : gcd(x,ab)=1}
      ≥ (3q ρρ - D_ES - 2^{ω-1})⁺ + (q ρρ - r - |blk| - 2^{ω-1})⁺`     (`link_pool`).

Here `q = n/6`, `D_E = |E ∖ A|`, `D_ES = Dd n A = |evens ∖ A|`, `r = Rr n A = |T ∖ A|`, and `ω` is
any bound for `ω₅(ab)` (`e = 2^{W₂(n)}` in the certificate, via `OmegaPair`).

Box forms (`conn_box`, `link_box`): in `q`-units, with the box penalties `dE = min(d,2)`,
`dS = min(d - dE, 1)` and the uniform shift `s` (`s = 1` for TU, where `t_act ≤ tq + 1`), each real
demand has at least `q · Λ_model(ra·rb) - 2^ω - s` candidates, where `ra ≤ ρ(a)`, `rb ≤ ρ(b)` are
the model socket values. This includes S2's remark `dE = min(d,2)` (M3): when `D_E > 2q` the
connector model bound is `≤ 0`.
-/

namespace Erdos883.Link

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn

/-! ## Basic class facts -/

lemma isE_iff_Ec (x : ℕ) : IsE x ↔ Ec x := Iff.rfl

lemma mem_ens {n x : ℕ} : x ∈ ens n ↔ x ∈ Icc 1 n ∧ (x % 6 = 2 ∨ x % 6 = 4) := by
  unfold ens; rw [mem_filter]

lemma mem_evs {n x : ℕ} : x ∈ evs n ↔ x ∈ Icc 1 n ∧ x % 2 = 0 := by
  unfold evs; rw [mem_filter]

lemma mem_tts {n x : ℕ} : x ∈ tts n ↔ x ∈ Icc 1 n ∧ x % 6 = 3 := by
  unfold tts; rw [mem_filter]

lemma mem_uns {n x : ℕ} : x ∈ uns n ↔ x ∈ Icc 1 n ∧ (x % 6 = 1 ∨ x % 6 = 5) := by
  unfold uns; rw [mem_filter]

lemma ens_subset_evs' (n : ℕ) : ens n ⊆ evs n := ens_subset_evs n

/-- `D_E ≤ D_ES`. -/
lemma card_ens_sdiff_le (n : ℕ) (A : Finset ℕ) : #(ens n \ A) ≤ Dd n A :=
  card_le_card (sdiff_subset_sdiff (ens_subset_evs n) (subset_refl A))

lemma coprime_of_mul {x a b : ℕ} (h : Nat.Coprime x (a * b)) :
    Nat.Coprime a x ∧ Nat.Coprime x b := by
  rw [Nat.coprime_mul_iff_right] at h
  exact ⟨h.1.symm, h.2⟩

lemma max_sub_le (X c : ℚ) (hc : 0 ≤ c) : max 0 X - c ≤ max 0 (X - c) := by
  rcases le_total X 0 with h | h
  · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
  · rw [max_eq_right h]; exact le_max_right _ _

/-! ## Connectors and pads (`E`-demands) -/

/-- **Pool count, `E`-demand.** Odd sockets `a, b` (units or `T`-elements), `ra ≤ ρ(a)`,
`rb ≤ ρ(b)`, `ω₅(ab) ≤ W`:
`(n/3)·ra·rb - |E ∖ A| - (2/3)·2^W ≤ #{x ∈ A ∩ E : gcd(a,x) = gcd(x,b) = 1}`. -/
theorem conn_pool {n : ℕ} {A : Finset ℕ} {a b W : ℕ} {ra rb : ℚ}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : Nat.Coprime a 2) (hb : Nat.Coprime b 2)
    (hra : 0 ≤ ra ∧ ra ≤ rho5 a) (hrb : 0 ≤ rb ∧ rb ≤ rho5 b) (hW : omega5 (a * b) ≤ W) :
    (n / 3 : ℚ) * ra * rb - #(ens n \ A) - 2 / 3 * 2 ^ W ≤
      #(A.filter fun x => IsE x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) := by
  have h1 := LE_lower n a b W ra rb ha0 hb0 ha hb hra hrb hW
  have hsub : {x ∈ Icc 1 n | Ec x ∧ Nat.Coprime x (a * b)} ⊆
      (A.filter fun x => IsE x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) ∪ (ens n \ A) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_sdiff, mem_ens]
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hxA, hx.2.1, coprime_of_mul hx.2.2⟩
    · exact Or.inr ⟨⟨hx.1, hx.2.1⟩, hxA⟩
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : (#{x ∈ Icc 1 n | Ec x ∧ Nat.Coprime x (a * b)} : ℚ) ≤
      #(A.filter fun x => IsE x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) + #(ens n \ A) := by
    exact_mod_cast h2
  linarith

/-! ## Links -/

/-- **Pool count, link.** Unit sockets `a, b` (coprime to 6), block `blk`, `ω₅(ab) ≤ W`:
`(3q ra rb - D_ES - 2^{W-1})⁺ + (q ra rb - r - |blk| - 2^{W-1})⁺ ≤ #(link candidates)`
(`q = n/6`; the even part and the `T ∖ blk` part are counted separately). -/
theorem link_pool {n : ℕ} {A : Finset ℕ} {a b W : ℕ} {ra rb : ℚ} (blk : Finset ℕ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : Nat.Coprime a 6) (hb : Nat.Coprime b 6)
    (hra : 0 ≤ ra ∧ ra ≤ rho5 a) (hrb : 0 ≤ rb ∧ rb ≤ rho5 b) (hW : omega5 (a * b) ≤ W) :
    max 0 ((n / 2 : ℚ) * ra * rb - Dd n A - 2 ^ W / 2) +
      max 0 ((n / 6 : ℚ) * ra * rb - Rr n A - #blk - 2 ^ W / 2) ≤
      #(A.filter fun x => IsLink blk x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) := by
  set C := A.filter fun x => IsLink blk x ∧ Nat.Coprime a x ∧ Nat.Coprime x b
  set CE := A.filter fun x => x % 2 = 0 ∧ Nat.Coprime a x ∧ Nat.Coprime x b
  set CT := A.filter fun x => (IsT x ∧ x ∉ blk) ∧ Nat.Coprime a x ∧ Nat.Coprime x b
  have hdisj : Disjoint CE CT := by
    rw [disjoint_left]
    intro x h1 h2
    rw [mem_filter] at h1 h2
    have := h2.2.1.1; unfold IsT at this; omega
  have hunion : CE ∪ CT ⊆ C := by
    intro x hx
    rw [mem_union] at hx
    rw [mem_filter]
    rcases hx with hx | hx <;> rw [mem_filter] at hx
    · exact ⟨hx.1, Or.inl hx.2.1, hx.2.2⟩
    · exact ⟨hx.1, Or.inr hx.2.1, hx.2.2⟩
  have hC : (#CE : ℚ) + #CT ≤ #C := by
    have := card_le_card hunion
    rw [card_union_of_disjoint hdisj] at this
    exact_mod_cast this
  -- evens
  have hE1 := LEv_lower n a b W ra rb ha0 hb0 ha hb hra hrb hW
  have hEsub : {x ∈ Icc 1 n | Ev x ∧ Nat.Coprime x (a * b)} ⊆ CE ∪ (evs n \ A) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_sdiff, mem_evs]
    have hev : x % 2 = 0 := by have := hx.2.1; unfold Ev at this; omega
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hxA, hev, coprime_of_mul hx.2.2⟩
    · exact Or.inr ⟨⟨hx.1, hev⟩, hxA⟩
  have hE2 : (#{x ∈ Icc 1 n | Ev x ∧ Nat.Coprime x (a * b)} : ℚ) ≤ #CE + Dd n A := by
    have := (card_le_card hEsub).trans (card_union_le _ _)
    unfold Dd; exact_mod_cast this
  -- T
  have hT1 := LT_lower n a b W ra rb ha0 hb0 ha hb hra hrb hW
  have hTsub : {x ∈ Icc 1 n | Tc x ∧ Nat.Coprime x (a * b)} ⊆ CT ∪ (tts n \ A) ∪ blk := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_union, mem_filter, mem_sdiff, mem_tts]
    have hT : x % 6 = 3 := hx.2.1
    by_cases hxA : x ∈ A
    · by_cases hb' : x ∈ blk
      · exact Or.inr hb'
      · exact Or.inl (Or.inl ⟨hxA, ⟨hT, hb'⟩, coprime_of_mul hx.2.2⟩)
    · exact Or.inl (Or.inr ⟨⟨hx.1, hT⟩, hxA⟩)
  have hT2 : (#{x ∈ Icc 1 n | Tc x ∧ Nat.Coprime x (a * b)} : ℚ) ≤ #CT + Rr n A + #blk := by
    have := ((card_le_card hTsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    unfold Rr; exact_mod_cast this
  have hCE0 : (0 : ℚ) ≤ #CE := by positivity
  have hCT0 : (0 : ℚ) ≤ #CT := by positivity
  have hm1 : max 0 ((n / 2 : ℚ) * ra * rb - Dd n A - 2 ^ W / 2) ≤ #CE :=
    max_le hCE0 (by linarith)
  have hm2 : max 0 ((n / 6 : ℚ) * ra * rb - Rr n A - #blk - 2 ^ W / 2) ≤ #CT :=
    max_le hCT0 (by linarith)
  linarith

/-- Link pool in the manuscript's form `(3qρρ - D_ES)⁺ + (qρρ - r - |blk|)⁺ - 2^W`. -/
theorem link_pool' {n : ℕ} {A : Finset ℕ} {a b W : ℕ} {ra rb : ℚ} (blk : Finset ℕ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : Nat.Coprime a 6) (hb : Nat.Coprime b 6)
    (hra : 0 ≤ ra ∧ ra ≤ rho5 a) (hrb : 0 ≤ rb ∧ rb ≤ rho5 b) (hW : omega5 (a * b) ≤ W) :
    max 0 ((n / 2 : ℚ) * ra * rb - Dd n A) + max 0 ((n / 6 : ℚ) * ra * rb - Rr n A - #blk)
      - 2 ^ W ≤ #(A.filter fun x => IsLink blk x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) := by
  have h := link_pool (n := n) (A := A) blk ha0 hb0 ha hb hra hrb hW
  have hW0 : (0 : ℚ) ≤ 2 ^ W / 2 := by positivity
  have h1 := max_sub_le ((n / 2 : ℚ) * ra * rb - Dd n A) (2 ^ W / 2) hW0
  have h2 := max_sub_le ((n / 6 : ℚ) * ra * rb - Rr n A - #blk) (2 ^ W / 2) hW0
  linarith

/-! ## Box forms (`q`-units, model penalties) -/

/-- The model connector/pad lower bound (in `q`-units): `2P - dE`. -/
def connLB (dE P : ℚ) : ℚ := 2 * P - dE

/-- The model link lower bound (in `q`-units): `(3P - dE - dS)⁺ + (P - ρ_hi - t)⁺`. -/
def linkLB (dE dS rh t P : ℚ) : ℚ := max 0 (3 * P - dE - dS) + max 0 (P - rh - t)

lemma connLB_mono (dE : ℚ) : Monotone (connLB dE) := fun _ _ h => by unfold connLB; linarith

lemma linkLB_mono (dE dS rh t : ℚ) : Monotone (linkLB dE dS rh t) := fun P P' h => by
  unfold linkLB
  exact add_le_add (max_le_max le_rfl (by linarith)) (max_le_max le_rfl (by linarith))

/-- **Connector / pad, box form** (with S2's M3 remark `dE = min(d,2)`). If the real deletion
count satisfies `|E ∖ A| ≤ d·q` (`q = n/6`; e.g. `D ≤ (κ_hi - ρ_lo) q`), then
`q · (2·ra·rb - min(d,2)) - 2^W ≤ #candidates`. -/
theorem conn_box {n : ℕ} {A : Finset ℕ} {a b W : ℕ} {ra rb d : ℚ}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : Nat.Coprime a 2) (hb : Nat.Coprime b 2)
    (hra : 0 ≤ ra ∧ ra ≤ rho5 a) (hrb : 0 ≤ rb ∧ rb ≤ rho5 b) (hW : omega5 (a * b) ≤ W)
    (hD : (#(ens n \ A) : ℚ) ≤ d * (n / 6)) :
    (n / 6 : ℚ) * connLB (min d 2) (ra * rb) - 2 ^ W ≤
      #(A.filter fun x => IsE x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) := by
  have h := conn_pool (n := n) (A := A) ha0 hb0 ha hb hra hrb hW
  have hq : (0 : ℚ) ≤ n / 6 := by positivity
  have hW0 : (0 : ℚ) ≤ 2 ^ W := by positivity
  have hc0 : (0 : ℚ) ≤ #(A.filter fun x => IsE x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) := by
    positivity
  have hP1 : ra * rb ≤ 1 := by
    have := rho5_le_one a; have := rho5_le_one b
    nlinarith [hra.1, hrb.1, hra.2, hrb.2]
  unfold connLB
  rcases le_total d 2 with hd | hd
  · rw [min_eq_left hd]
    have e : (n / 3 : ℚ) * ra * rb = (n / 6) * (2 * (ra * rb)) := by ring
    nlinarith
  · rw [min_eq_right hd]
    have : (n / 6 : ℚ) * (2 * (ra * rb) - 2) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hq; linarith
    linarith

/-- **Link, box form.** Real deletions `D_ES ≤ (dE + dS)·q`, `r ≤ rh·q`, block size
`|blk| ≤ t·q + s` (`s ≥ 0`; `s = 1` for TU): then
`q · linkLB(dE,dS,rh,t)(ra·rb) - 2^W - s ≤ #candidates`. -/
theorem link_box {n : ℕ} {A : Finset ℕ} {a b W : ℕ} {ra rb dE dS rh t s : ℚ} (blk : Finset ℕ)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : Nat.Coprime a 6) (hb : Nat.Coprime b 6)
    (hra : 0 ≤ ra ∧ ra ≤ rho5 a) (hrb : 0 ≤ rb ∧ rb ≤ rho5 b) (hW : omega5 (a * b) ≤ W)
    (hD : (Dd n A : ℚ) ≤ (dE + dS) * (n / 6)) (hr : (Rr n A : ℚ) ≤ rh * (n / 6))
    (hblk : (#blk : ℚ) ≤ t * (n / 6) + s) (hs : 0 ≤ s) :
    (n / 6 : ℚ) * linkLB dE dS rh t (ra * rb) - 2 ^ W - s ≤
      #(A.filter fun x => IsLink blk x ∧ Nat.Coprime a x ∧ Nat.Coprime x b) := by
  have h := link_pool' (n := n) (A := A) blk ha0 hb0 ha hb hra hrb hW
  have hq : (0 : ℚ) ≤ n / 6 := by positivity
  unfold linkLB
  have e1 : (n / 6 : ℚ) * max 0 (3 * (ra * rb) - dE - dS) =
      max 0 ((n / 6 : ℚ) * (3 * (ra * rb) - dE - dS)) := by
    rw [mul_max_of_nonneg _ _ hq, mul_zero]
  have e2 : (n / 6 : ℚ) * max 0 (ra * rb - rh - t) = max 0 ((n / 6 : ℚ) * (ra * rb - rh - t)) := by
    rw [mul_max_of_nonneg _ _ hq, mul_zero]
  have h1 : max 0 ((n / 6 : ℚ) * (3 * (ra * rb) - dE - dS)) ≤
      max 0 ((n / 2 : ℚ) * ra * rb - Dd n A) :=
    max_le_max le_rfl (by nlinarith)
  have h2 : max 0 ((n / 6 : ℚ) * (ra * rb - rh - t)) - s ≤
      max 0 ((n / 6 : ℚ) * ra * rb - Rr n A - #blk) := by
    refine le_trans (max_sub_le _ _ hs) (max_le_max le_rfl ?_)
    nlinarith
  rw [mul_add, e1, e2]
  linarith

end Erdos883.Link
