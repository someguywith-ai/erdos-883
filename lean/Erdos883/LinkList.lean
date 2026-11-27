import Erdos883.LinkBox

/-!
# Link (F3), part 5: the real Hall list of a strategy (instance → lower-bound list)

For any socket sequence `b` (the big vertices of a cycle shape, `Assembly.demand`) whose
vertices lie in `A ⊆ [1,n]`, are odd (`T` or `U`), and are units at link positions, every demand
`d < m` has at least `λ_d` candidates, where (in `q`-units, `q = n/6`)

* `λ_d = q·(2 ρ(b_d) ρ(b_{d+1}) - min(δ,2)) - 2^W`  for `E`-demands (`d < tE`),
* `λ_d = q·linkLB(dE,dS,ρ_hi,t)(ρ(b_d) ρ(b_{d+1})) - 2^W - s`  for links,

with `W` any bound for `ω₅(ab)` on `[1,n]²` (`OmegaPair n W`; `2^W = e`), `|E∖A| ≤ δ q`,
`D ≤ (dE + dS) q`, `r ≤ ρ_hi q`, `|block| ≤ t q + s`. These are the "ρ-only lower bounds" of
Domination (Thm 9.1); each is monotone in both socket values (`connLB_mono`, `linkLB_mono`), so
replacing `ρ(b_d)` by any smaller model socket value keeps the bound.

`TUStrategy.demand_lb` and `UUStrategy.demand_lb` specialise this to `Assembly`'s strategies.
-/

namespace Erdos883.Link

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym

/-- The real ρ-only lower bound of demand `d` (`q`-units folded in). -/
def realLB (n : ℕ) (W : ℕ) (δ dE dS rh t s : ℚ) (b : ℕ → ℕ) (tE d : ℕ) : ℚ :=
  if d < tE then (n / 6 : ℚ) * connLB (min δ 2) (rho5 (b d) * rho5 (b (d + 1))) - 2 ^ W
  else (n / 6 : ℚ) * linkLB dE dS rh t (rho5 (b d) * rho5 (b (d + 1))) - 2 ^ W - s

lemma coprime2_of_odd {x : ℕ} (h : IsT x ∨ IsU x) : Nat.Coprime x 2 := by
  have := odd_of_TU h
  rw [Nat.coprime_two_right]; exact Nat.odd_iff.2 this

lemma coprime6_of_U {x : ℕ} (h : IsU x) : Nat.Coprime x 6 := by
  unfold IsU at h
  rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.coprime_mul_iff_right]
  constructor
  · rw [Nat.coprime_two_right]; exact Nat.odd_iff.2 (by omega)
  · rw [Nat.Coprime, Nat.gcd_comm, ← Nat.Coprime, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega

lemma pos_of_mem {n x : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hx : x ∈ A) : x ≠ 0 ∧ x ≤ n := by
  have := mem_Icc.1 (hA hx); omega

/-- **The real Hall list dominates the ρ-only list** (generic socket sequence). -/
theorem demand_lb {n : ℕ} {A : Finset ℕ} {W : ℕ} {δ dE dS rh t s : ℚ} (b : ℕ → ℕ) (tE : ℕ)
    (blk : Finset ℕ) (hA : A ⊆ Icc 1 n) (hW : OmegaPair n W)
    (hDE : (#(ens n \ A) : ℚ) ≤ δ * (n / 6)) (hD : (Dd n A : ℚ) ≤ (dE + dS) * (n / 6))
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (hblk : (#blk : ℚ) ≤ t * (n / 6) + s) (hs : 0 ≤ s)
    (d : ℕ) (hbA : b d ∈ A ∧ b (d + 1) ∈ A)
    (hodd : (IsT (b d) ∨ IsU (b d)) ∧ (IsT (b (d + 1)) ∨ IsU (b (d + 1))))
    (hU : tE ≤ d → IsU (b d) ∧ IsU (b (d + 1))) :
    realLB n W δ dE dS rh t s b tE d ≤ #(demand A b tE blk d) := by
  obtain ⟨ha0, han⟩ := pos_of_mem hA hbA.1
  obtain ⟨hb0, hbn⟩ := pos_of_mem hA hbA.2
  have hω := hW _ _ ha0 hb0 han hbn
  have hra : 0 ≤ rho5 (b d) ∧ rho5 (b d) ≤ rho5 (b d) := ⟨rho5_nonneg _, le_rfl⟩
  have hrb : 0 ≤ rho5 (b (d + 1)) ∧ rho5 (b (d + 1)) ≤ rho5 (b (d + 1)) :=
    ⟨rho5_nonneg _, le_rfl⟩
  unfold realLB demand
  by_cases hd : d < tE
  · rw [ite_eq_left hd]
    have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsE x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_left hd]
    rw [e]
    exact conn_box ha0 hb0 (coprime2_of_odd hodd.1) (coprime2_of_odd hodd.2) hra hrb hω hDE
  · rw [ite_eq_right hd]
    have e : (A.filter fun x => PosClass tE blk d x ∧ Nat.Coprime (b d) x ∧
        Nat.Coprime x (b (d + 1))) =
        A.filter fun x => IsLink blk x ∧ Nat.Coprime (b d) x ∧ Nat.Coprime x (b (d + 1)) := by
      apply filter_congr; intro x _; unfold PosClass; rw [ite_eq_right hd]
    rw [e]
    obtain ⟨hu1, hu2⟩ := hU (not_lt.1 hd)
    exact link_box blk ha0 hb0 (coprime6_of_U hu1) (coprime6_of_U hu2) hra hrb hω hD hr hblk hs

lemma card_block_le (t : ℕ) (τ : ℕ → ℕ) : #(block t τ) ≤ t := by
  unfold block
  exact card_image_le.trans (by rw [card_range])

/-- **TU strategy**: every demand `d < m` has at least `realLB … d` candidates. Here `tm` is the
model's `t` and `S.t ≤ tm·q + s` (`s = 1` for P1's TU split `t_act = ⌊tq⌋ + 1`). -/
theorem TUStrategy.demand_lb {n : ℕ} {A : Finset ℕ} {m W : ℕ} {δ dE dS rh tm s : ℚ}
    (S : TUStrategy A m) (hA : A ⊆ Icc 1 n) (hW : OmegaPair n W)
    (hDE : (#(ens n \ A) : ℚ) ≤ δ * (n / 6)) (hD : (Dd n A : ℚ) ≤ (dE + dS) * (n / 6))
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (ht : (S.t : ℚ) ≤ tm * (n / 6) + s) (hs : 0 ≤ s) :
    ∀ d < m, realLB n W δ dE dS rh tm s (bTU S.t S.τ S.w) S.t d ≤ #(S.demands d) := by
  intro d hd
  have hblk : (#(block S.t S.τ) : ℚ) ≤ tm * (n / 6) + s :=
    le_trans (by exact_mod_cast card_block_le S.t S.τ) ht
  have hcls : ∀ i ≤ m, bTU S.t S.τ S.w i ∈ A ∧ (IsT (bTU S.t S.τ S.w i) ∨ IsU (bTU S.t S.τ S.w i))
      ∧ (S.t ≤ i → IsU (bTU S.t S.τ S.w i)) := by
    intro i hi
    have := S.hm
    unfold bTU
    by_cases h : i < S.t
    · rw [ite_eq_left h]
      exact ⟨S.hτA i h, Or.inl (S.hτT i h), fun h' => absurd h' (not_le.2 h)⟩
    · rw [ite_eq_right h]
      exact ⟨S.hwA _ (by omega), Or.inr (S.hwU _ (by omega)), fun _ => S.hwU _ (by omega)⟩
  have h1 := hcls d (by omega)
  have h2 := hcls (d + 1) (by omega)
  exact Link.demand_lb (bTU S.t S.τ S.w) S.t (block S.t S.τ) hA hW hDE hD hr hblk hs d
    ⟨h1.1, h2.1⟩ ⟨h1.2.1, h2.2.1⟩ (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)

/-- **UU / UU0 strategy**: every demand `d < m` has at least `realLB … d` candidates
(`tE = uuE t`; for UU `s = 0` since `t_act = ⌊tq⌋ ≤ tq`). -/
theorem UUStrategy.demand_lb {n : ℕ} {A : Finset ℕ} {m W : ℕ} {δ dE dS rh tm s : ℚ}
    (S : UUStrategy A m) (hA : A ⊆ Icc 1 n) (hW : OmegaPair n W)
    (hDE : (#(ens n \ A) : ℚ) ≤ δ * (n / 6)) (hD : (Dd n A : ℚ) ≤ (dE + dS) * (n / 6))
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (ht : (S.t : ℚ) ≤ tm * (n / 6) + s) (hs : 0 ≤ s) :
    ∀ d < m, realLB n W δ dE dS rh tm s (bUU S.t S.u' S.τ S.w) (uuE S.t) d ≤ #(S.demands d) := by
  intro d hd
  have hblk : (#(block S.t S.τ) : ℚ) ≤ tm * (n / 6) + s :=
    le_trans (by exact_mod_cast card_block_le S.t S.τ) ht
  have hcls : ∀ i ≤ m, bUU S.t S.u' S.τ S.w i ∈ A ∧
      (IsT (bUU S.t S.u' S.τ S.w i) ∨ IsU (bUU S.t S.u' S.τ S.w i)) ∧
      (uuE S.t ≤ i → i ≠ 0 → IsU (bUU S.t S.u' S.τ S.w i)) := by
    intro i hi
    have := S.hm
    have := S.hj
    unfold bUU
    by_cases h0 : i = 0
    · rw [ite_eq_left h0]
      exact ⟨S.hu'A, Or.inr S.hu'U, fun _ h => absurd h0 h⟩
    · rw [ite_eq_right h0]
      by_cases h : i ≤ S.t
      · rw [ite_eq_left h]
        refine ⟨S.hτA _ (by omega), Or.inl (S.hτT _ (by omega)), fun hE _ => ?_⟩
        unfold uuE at hE
        split_ifs at hE with ht0 <;> omega
      · rw [ite_eq_right h]
        exact ⟨S.hwA _ (by omega), Or.inr (S.hwU _ (by omega)), fun _ _ => S.hwU _ (by omega)⟩
  have h1 := hcls d (by omega)
  have h2 := hcls (d + 1) (by omega)
  refine Link.demand_lb (bUU S.t S.u' S.τ S.w) (uuE S.t) (block S.t S.τ) hA hW hDE hD hr hblk hs
    d ⟨h1.1, h2.1⟩ ⟨h1.2.1, h2.2.1⟩ (fun h => ⟨?_, h2.2.2 (by omega) (by omega)⟩)
  by_cases h0 : d = 0
  · subst h0; unfold bUU; rw [ite_eq_left rfl]; exact S.hu'U
  · exact h1.2.2 h h0

end Erdos883.Link
