import Erdos883.LinkPool
import Erdos883.AsymBoundary

/-!
# Link (F3), part 2: existence of the defect partner (manuscript Prop. 9.2, explicit constants)

`u*` is a unit (`gcd(u*,6) = 1`), `ρ(u*) ≥ rs`, `ω₅(u*) ≤ W`, `q = n/6`.

* **TU** (`tu_partner_count`): the number of `τ ∈ T_A` coprime to `u*` with `ρ(τ) ≥ x` is at least
  `q·rs - 2^W/2 - #{τ ∈ T : ρ(τ) < x} - r`.
  Box form (`tu_partner_box`): `≥ q·(rs - F_T(x) - ρ_hi) - 2^W/2` whenever
  `#{τ ∈ T : ρ(τ) < x} ≤ q·F_T(x)` and `r ≤ ρ_hi q`.
* **UU** (`uu_partner_count`): the number of `u' ∈ U_A ∖ {u*}` coprime to `u*` with `ρ(u') ≥ y` is
  at least `2q·rs - (2/3)2^W - #{v ∈ U : ρ(v) < y} - (|U| - k) - 1`.
  Box form (`uu_partner_box`): `≥ q·(κ_lo - F_U(y) - 2(1 - rs)) - (2/3)·2^W - 5/3`
  (using `|U| ≤ 2q + 2/3`); i.e. **the loss is `≤ (2/3)·2^ω + 5/3`**.
* Existence (`tu_partner_exists`, `uu_partner_exists`): if the model surplus exceeds `THR` and
  `THR·q ≥ loss`, a partner exists. `thr34_ok`: with `THR = 34·u₁`, `u₁ = 6/N₁ ≥ 6/n` and
  `W ≤ 5` (e.g. `W ≤ 4` for `n < 85085`, `omega5_le_four`), `THR·q ≥ 34 ≥ (2/3)2^W + 5/3`.

The counts `#{x ∈ X : ρ(x) < y}` are exactly M1's `F^<` (Lemma `lem:valid`(b)): any upper bound
`q·F` may be used.
-/

namespace Erdos883.Link

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym

/-! ## TU partner -/

theorem tu_partner_count {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs x : ℚ} (hu0 : u ≠ 0)
    (hu : Nat.Coprime u 6) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W) :
    (n / 6 : ℚ) * rs - 2 ^ W / 2 - #((tts n).filter fun τ => rho5 τ < x) - Rr n A ≤
      #(A.filter fun τ => IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ) := by
  have h1 := LT1_lower n u W rs hu0 hu hrs hW
  have hsub : {τ ∈ Icc 1 n | Tc τ ∧ Nat.Coprime τ u} ⊆
      (A.filter fun τ => IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ) ∪
        ((tts n).filter fun τ => rho5 τ < x) ∪ (tts n \ A) := by
    intro τ hτ
    rw [mem_filter] at hτ
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_sdiff, mem_tts]
    have hT : τ % 6 = 3 := hτ.2.1
    by_cases hτA : τ ∈ A
    · by_cases hx : x ≤ rho5 τ
      · exact Or.inl (Or.inl ⟨hτA, hT, hτ.2.2.symm, hx⟩)
      · exact Or.inl (Or.inr ⟨⟨hτ.1, hT⟩, not_le.1 hx⟩)
    · exact Or.inr ⟨⟨hτ.1, hT⟩, hτA⟩
  have h2 := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  have h3 : (#{τ ∈ Icc 1 n | Tc τ ∧ Nat.Coprime τ u} : ℚ) ≤
      #(A.filter fun τ => IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ) +
        #((tts n).filter fun τ => rho5 τ < x) + Rr n A := by
    unfold Rr; exact_mod_cast h2
  linarith

theorem tu_partner_box {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs x FT rh : ℚ} (hu0 : u ≠ 0)
    (hu : Nat.Coprime u 6) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W)
    (hF : (#((tts n).filter fun τ => rho5 τ < x) : ℚ) ≤ (n / 6) * FT)
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) :
    (n / 6 : ℚ) * (rs - FT - rh) - 2 ^ W / 2 ≤
      #(A.filter fun τ => IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ) := by
  have := tu_partner_count (n := n) (A := A) (x := x) hu0 hu hrs hW
  nlinarith

theorem tu_partner_exists {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs x FT rh THR : ℚ} (hu0 : u ≠ 0)
    (hu : Nat.Coprime u 6) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W)
    (hF : (#((tts n).filter fun τ => rho5 τ < x) : ℚ) ≤ (n / 6) * FT)
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (hsur : THR < rs - FT - rh)
    (hTHR : 2 ^ W / 2 ≤ THR * (n / 6)) (hn : 0 < n) :
    ∃ τ ∈ A, IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ := by
  have h := tu_partner_box (A := A) hu0 hu hrs hW hF hr
  have hq : (0 : ℚ) < n / 6 := by positivity
  have : (0 : ℚ) < #(A.filter fun τ => IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ) := by nlinarith
  obtain ⟨τ, hτ⟩ := card_pos.1 (by exact_mod_cast this)
  rw [mem_filter] at hτ
  exact ⟨τ, hτ.1, hτ.2⟩

/-! ## UU partner -/

lemma card_uns_le (n : ℕ) : ((uns n).card : ℚ) ≤ n / 3 + 2 / 3 := by
  rw [card_uns_eq]
  have h : 3 * ((n + 5) / 6 + (n + 1) / 6) ≤ n + 2 := by omega
  have : (3 : ℚ) * (((n + 5) / 6 + (n + 1) / 6 : ℕ) : ℚ) ≤ n + 2 := by exact_mod_cast h
  linarith

lemma kA_le_uns {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : kA A ≤ (uns n).card :=
  card_le_card (filterU_subset_uns hA)

theorem uu_partner_count {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs y : ℚ} (hA : A ⊆ Icc 1 n)
    (hu0 : u ≠ 0) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W) :
    (n / 3 : ℚ) * rs - 2 / 3 * 2 ^ W - #((uns n).filter fun v => rho5 v < y) -
        ((uns n).card - kA A) - 1 ≤
      #(A.filter fun v => IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v) := by
  have h1 := LU1_lower n u W rs hu0 hrs hW
  have hsub : {v ∈ Icc 1 n | Uc v ∧ Nat.Coprime v u} ⊆
      (A.filter fun v => IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v) ∪
        ((uns n).filter fun v => rho5 v < y) ∪ (uns n \ A) ∪ {u} := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_union, mem_union, mem_union, mem_filter, mem_filter, mem_sdiff, mem_uns,
      mem_singleton]
    have hU : v % 6 = 1 ∨ v % 6 = 5 := hv.2.1
    by_cases hvu : v = u
    · exact Or.inr hvu
    by_cases hvA : v ∈ A
    · by_cases hy : y ≤ rho5 v
      · exact Or.inl (Or.inl (Or.inl ⟨hvA, hU, hvu, hv.2.2.symm, hy⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hv.1, hU⟩, not_le.1 hy⟩))
    · exact Or.inl (Or.inr ⟨⟨hv.1, hU⟩, hvA⟩)
  have h2 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hUA : (uns n \ A).card + kA A = (uns n).card := by
    have := card_sdiff_add_card_inter (uns n) A
    have e : uns n ∩ A = A.filter IsU := by
      ext v; simp only [mem_inter, mem_filter, mem_uns]
      constructor
      · rintro ⟨⟨_, h⟩, hv⟩; exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩; exact ⟨⟨hA hv, h⟩, hv⟩
    rw [e] at this; unfold kA; omega
  have hUA' : ((uns n \ A).card : ℚ) = (uns n).card - kA A := by
    have : (((uns n \ A).card + kA A : ℕ) : ℚ) = (uns n).card := by exact_mod_cast hUA
    push_cast at this; linarith
  have h3 : (#{v ∈ Icc 1 n | Uc v ∧ Nat.Coprime v u} : ℚ) ≤
      #(A.filter fun v => IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v) +
        #((uns n).filter fun v => rho5 v < y) + #(uns n \ A) + 1 := by
    have : #({u} : Finset ℕ) = 1 := card_singleton u
    rw [this] at h2; exact_mod_cast h2
  rw [hUA'] at h3
  linarith

/-- **UU partner, box form**: loss `(2/3)·2^W + 5/3`. -/
theorem uu_partner_box {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs y FU kl : ℚ} (hA : A ⊆ Icc 1 n)
    (hu0 : u ≠ 0) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W)
    (hF : (#((uns n).filter fun v => rho5 v < y) : ℚ) ≤ (n / 6) * FU)
    (hk : kl * (n / 6) ≤ (kA A : ℚ)) :
    (n / 6 : ℚ) * (kl - FU - 2 * (1 - rs)) - 2 / 3 * 2 ^ W - 5 / 3 ≤
      #(A.filter fun v => IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v) := by
  have h := uu_partner_count (y := y) hA hu0 hrs hW
  have := card_uns_le n
  nlinarith

theorem uu_partner_exists {n : ℕ} {A : Finset ℕ} {u W : ℕ} {rs y FU kl THR : ℚ}
    (hA : A ⊆ Icc 1 n) (hu0 : u ≠ 0) (hrs : rs ≤ rho5 u) (hW : omega5 u ≤ W)
    (hF : (#((uns n).filter fun v => rho5 v < y) : ℚ) ≤ (n / 6) * FU)
    (hk : kl * (n / 6) ≤ (kA A : ℚ)) (hsur : THR < kl - FU - 2 * (1 - rs))
    (hTHR : 2 / 3 * 2 ^ W + 5 / 3 ≤ THR * (n / 6)) (hn : 0 < n) :
    ∃ v ∈ A, IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v := by
  have h := uu_partner_box (y := y) hA hu0 hrs hW hF hk
  have hq : (0 : ℚ) < n / 6 := by positivity
  have : (0 : ℚ) < #(A.filter fun v => IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v) := by
    nlinarith
  obtain ⟨v, hv⟩ := card_pos.1 (by exact_mod_cast this)
  rw [mem_filter] at hv
  exact ⟨v, hv.1, hv.2⟩

/-! ## The existence threshold `THR = 34·u₁` -/

/-- `ω₅(u) ≤ 4` for `1 ≤ u ≤ n < 85085 = 5·7·11·13·17` (so on the whole range `n ≤ 81578`). -/
theorem omega5_le_four {n u : ℕ} (hn : n < 85085) (hu0 : u ≠ 0) (hu : u ≤ n) : omega5 u ≤ 4 :=
  Nat.lt_succ_iff.1 (omega5_lt_of_prod_gt n 5 (by decide) (by
    have : (∏ i ∈ range 5, L i) = 85085 := by decide +kernel
    omega) u hu0 hu)

/-- With `THR = 34·u₁`, `u₁ = 6/N₁`, `N₁ ≤ n`, and `W ≤ 5`: both partner losses are covered,
`2^W/2 ≤ (2/3)·2^W + 5/3 ≤ 34 ≤ THR·q`. -/
theorem thr34_ok {n N1 W : ℕ} (hN1 : 0 < N1) (hn : N1 ≤ n) (hW : W ≤ 5) :
    2 ^ W / 2 ≤ (34 * (6 / (N1 : ℚ))) * (n / 6) ∧
      2 / 3 * 2 ^ W + 5 / 3 ≤ (34 * (6 / (N1 : ℚ))) * (n / 6) := by
  have hN : (0 : ℚ) < N1 := by exact_mod_cast hN1
  have hnN : (N1 : ℚ) ≤ n := by exact_mod_cast hn
  have e : (34 * (6 / (N1 : ℚ))) * (n / 6) = 34 * (n / N1) := by field_simp
  have h1 : (1 : ℚ) ≤ n / N1 := by rw [le_div_iff₀ hN]; linarith
  have h2 : (2 : ℚ) ^ W ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hW
  rw [e]
  constructor <;> nlinarith

end Erdos883.Link
