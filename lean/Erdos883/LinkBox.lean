import Erdos883.LinkRank

/-!
# Link (F3), part 4: box-cover facts M1–M5 (S2 `GAPS.md` §3) and the window bookkeeping

All in `q = n/6` units (`q` real). For an instance `(n, A, m)` with `|A| = f(n)+1`:
`k = kA A`, `r = Rr n A`, `D = Dd n A` (deleted evens `= D_E + D_S`), and
`D = k - 1 - r` (`Dd_eq`).

* `BoxReal n A m kl kh rl rh muh` : the real parameters lie in the (closed) box
  `kl q ≤ k ≤ kh q`, `rl q ≤ r ≤ rh q`, `m ≤ muh q`; `boxReal_of_inBox` from P1's `InBox`.
* M1/M2 : `k ≥ kl q`, `r ≤ rh q` (fields); M3 : `D ≤ (kh - rl) q - 1` (`D_le`), and with
  `d = kh - rl`, `dE = min(d,2)`, `dS = min(d - dE, 1)`: `D ≤ (dE + dS) q` (`D_le_dEdS`, using
  `D ≤ |evens| ≤ 3q`) and `D_E ≤ d q` (`DE_le`) — the inputs of `conn_box`/`link_box`.
* `card_T_ge`/`card_T_le` : `q - 1/3 ≤ |T| ≤ q + 1/2`; `card_TA_ge` : `|T_A| ≥ (1 - rh) q - 1/3`.
* `k_le_two_u1` (M1 boundary lemma): `k ≤ 2q + 2/3 ≤ (2 + u₁) q` for `n ≥ N₁`.
* `slack_identity` (Lemma 3.8): `|T_A| + k - (m+1) = |T| + D - m`.
* Windows: `SH·q ≥ 4` for `SH = 4u₁` (`SH_q`), and the four position bounds
  `(lo + l)·q ≤ |S| - |F|` needed by `win_H1` (bridge TU/UU, `T` block TU/UU).
* Split arithmetic (M4, Cell-Lemma (H2) obligations): `split_TU`, `split_UU`.
-/

namespace Erdos883.Link

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym

/-! ## The basic identity -/

/-- `D = k - 1 - r` for `|A| = f(n) + 1`. -/
theorem Dd_eq {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : A.card = f n + 1) :
    Dd n A + Rr n A + 1 = kA A := by
  have := card_split hA
  have e1 := card_sdiff_inter (evs n) A
  have e2 := card_sdiff_inter (tts n) A
  have := f_eq n
  unfold Dd Rr kA
  omega

/-! ## Class sizes -/

theorem card_T_ge (n : ℕ) : (n / 6 : ℚ) - 1 / 3 ≤ (tts n).card := by
  rw [card_tts]
  have h : n ≤ 6 * ((n + 3) / 6) + 2 := by omega
  have : (n : ℚ) ≤ 6 * (((n + 3) / 6 : ℕ) : ℚ) + 2 := by exact_mod_cast h
  linarith

theorem card_T_le (n : ℕ) : ((tts n).card : ℚ) ≤ n / 6 + 1 / 2 := by
  rw [card_tts]
  have h : 6 * ((n + 3) / 6) ≤ n + 3 := by omega
  have : 6 * (((n + 3) / 6 : ℕ) : ℚ) ≤ n + 3 := by exact_mod_cast h
  linarith

theorem card_evs_le (n : ℕ) : ((evs n).card : ℚ) ≤ 3 * (n / 6) := by
  rw [card_evs]
  have h : 2 * (n / 2) ≤ n := by omega
  have : 2 * ((n / 2 : ℕ) : ℚ) ≤ n := by exact_mod_cast h
  linarith

theorem Dd_le_evs (n : ℕ) (A : Finset ℕ) : Dd n A ≤ (evs n).card :=
  card_le_card sdiff_subset

/-! ## Boxes -/

/-- The real parameters lie in the closed box `[kl,kh] × [rl,rh] × (·, muh]` (`q`-units). -/
def BoxReal (n : ℕ) (A : Finset ℕ) (m : ℕ) (kl kh rl rh muh : ℚ) : Prop :=
  kl * (n / 6) ≤ (kA A : ℚ) ∧ (kA A : ℚ) ≤ kh * (n / 6) ∧
  rl * (n / 6) ≤ (Rr n A : ℚ) ∧ (Rr n A : ℚ) ≤ rh * (n / 6) ∧ (m : ℚ) ≤ muh * (n / 6)

/-- P1's grid box `(ia, ib, ic)/20`. -/
theorem boxReal_of_inBox {n : ℕ} {A : Finset ℕ} {m ia ib ic : ℕ}
    (h : InBox n A m ia ib ic) :
    BoxReal n A m (ia / 20) ((ia + 1) / 20) (ib / 20) ((ib + 1) / 20) ((ic + 1) / 20) ∧
      (ic / 20 : ℚ) * (n / 6) < m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c1 : ((ia * n : ℕ) : ℚ) ≤ ((120 * kA A : ℕ) : ℚ) := by exact_mod_cast h1
  have c2 : ((120 * kA A : ℕ) : ℚ) ≤ (((ia + 1) * n : ℕ) : ℚ) := by exact_mod_cast h2
  have c3 : ((ib * n : ℕ) : ℚ) ≤ ((120 * Rr n A : ℕ) : ℚ) := by exact_mod_cast h3
  have c4 : ((120 * Rr n A : ℕ) : ℚ) ≤ (((ib + 1) * n : ℕ) : ℚ) := by exact_mod_cast h4
  have c5 : ((ic * n : ℕ) : ℚ) < ((120 * m : ℕ) : ℚ) := by exact_mod_cast h5
  have c6 : ((120 * m : ℕ) : ℚ) ≤ (((ic + 1) * n : ℕ) : ℚ) := by exact_mod_cast h6
  push_cast at c1 c2 c3 c4 c5 c6
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> nlinarith

variable {n : ℕ} {A : Finset ℕ} {m : ℕ} {kl kh rl rh muh : ℚ}

/-- **M3**: `D ≤ (kh - rl) q - 1`. -/
theorem D_le (hA : A ⊆ Icc 1 n) (hc : A.card = f n + 1)
    (hB : BoxReal n A m kl kh rl rh muh) : (Dd n A : ℚ) ≤ (kh - rl) * (n / 6) - 1 := by
  have h := Dd_eq hA hc
  have : ((Dd n A + Rr n A + 1 : ℕ) : ℚ) = (kA A : ℚ) := by exact_mod_cast h
  push_cast at this
  obtain ⟨_, h2, h3, _, _⟩ := hB
  nlinarith

/-- **M3** (deletion split): `D_E ≤ D ≤ d q`. -/
theorem DE_le (hA : A ⊆ Icc 1 n) (hc : A.card = f n + 1)
    (hB : BoxReal n A m kl kh rl rh muh) : (#(ens n \ A) : ℚ) ≤ (kh - rl) * (n / 6) := by
  have h1 : (#(ens n \ A) : ℚ) ≤ Dd n A := by exact_mod_cast card_ens_sdiff_le n A
  have := D_le hA hc hB
  linarith

/-- **M3** (S2): with `dE = min(d,2)`, `dS = min(d - dE, 1)`, `D ≤ (dE + dS) q`. -/
theorem D_le_dEdS {d : ℚ} (hD : (Dd n A : ℚ) ≤ d * (n / 6)) :
    (Dd n A : ℚ) ≤ (min d 2 + min (d - min d 2) 1) * (n / 6) := by
  have h3 : (Dd n A : ℚ) ≤ 3 * (n / 6) :=
    le_trans (by exact_mod_cast Dd_le_evs n A) (card_evs_le n)
  rcases le_total d 2 with h | h
  · rw [min_eq_left h, sub_self, min_eq_left (by norm_num : (0 : ℚ) ≤ 1)]; simpa using hD
  · rw [min_eq_right h]
    rcases le_total (d - 2) 1 with h' | h'
    · rw [min_eq_left h']; simpa using hD
    · rw [min_eq_right h']; norm_num; exact h3

/-- `|T_A| ≥ (1 - rh) q - 1/3`. -/
theorem card_TA_ge (hB : BoxReal n A m kl kh rl rh muh) :
    (1 - rh) * (n / 6) - 1 / 3 ≤ ((tts n ∩ A).card : ℚ) := by
  have h := card_TA n A
  have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
  push_cast at this
  have := card_T_ge n
  obtain ⟨_, _, _, h4, _⟩ := hB
  nlinarith

/-- `r ≤ |T| ≤ q + 1/2`. -/
theorem r_le (n : ℕ) (A : Finset ℕ) : (Rr n A : ℚ) ≤ n / 6 + 1 / 2 := by
  have h : Rr n A ≤ (tts n).card := card_le_card sdiff_subset
  exact le_trans (by exact_mod_cast h) (card_T_le n)

/-- M1 boundary lemma: `k ≤ 2q + 2/3 ≤ (2 + u₁) q` when `N₁ ≤ n`, `u₁ = 6/N₁`. -/
theorem k_le_two_u1 (hA : A ⊆ Icc 1 n) {N1 : ℕ} (hN1 : 0 < N1) (hn : N1 ≤ n) :
    (kA A : ℚ) ≤ (2 + 6 / (N1 : ℚ)) * (n / 6) := by
  have h1 : (kA A : ℚ) ≤ (uns n).card := by exact_mod_cast kA_le_uns hA
  have h2 := card_uns_le n
  have hN : (0 : ℚ) < N1 := by exact_mod_cast hN1
  have hnN : (N1 : ℚ) ≤ n := by exact_mod_cast hn
  have e : (2 + 6 / (N1 : ℚ)) * (n / 6) = n / 3 + n / N1 := by field_simp; ring
  have h3 : (1 : ℚ) ≤ n / N1 := by rw [le_div_iff₀ hN]; linarith
  rw [e]; linarith

/-- Lemma 3.8 (slack): `|T_A| + k - (m+1) = |T| + D - m` (integers). -/
theorem slack_identity (hA : A ⊆ Icc 1 n) (hc : A.card = f n + 1) :
    ((tts n ∩ A).card : ℤ) + kA A - (m + 1) = (tts n).card + Dd n A - m := by
  have h1 := card_TA n A
  have h2 := Dd_eq hA hc
  omega

/-! ## Window position bounds (inputs of `win_H1`) -/

/-- `SH·q = 4n/N₁ ≥ 4` for `SH = 4u₁ = 24/N₁` and `N₁ ≤ n`. -/
theorem SH_q {N1 : ℕ} (hN1 : 0 < N1) (hn : N1 ≤ n) : (4 : ℚ) ≤ (4 * (6 / (N1 : ℚ))) * (n / 6) := by
  have hN : (0 : ℚ) < N1 := by exact_mod_cast hN1
  have hnN : (N1 : ℚ) ≤ n := by exact_mod_cast hn
  have e : (4 * (6 / (N1 : ℚ))) * (n / 6) = 4 * (n / N1) := by field_simp
  have h3 : (1 : ℚ) ≤ n / N1 := by rw [le_div_iff₀ hN]; linarith
  rw [e]; linarith

/-- Bridge window (`S = U_A`, forced `F ∋ u*` (TU, `|F| = 1`) or `{u*, u'}` (UU, `|F| ≤ 2`)):
`(κ_lo - SH)·q ≤ k - |F|` when `SH·q ≥ |F|`. -/
theorem pos_bridge {SH : ℚ} {F : Finset ℕ} (hB : BoxReal n A m kl kh rl rh muh)
    (hSH : (F.card : ℚ) ≤ SH * (n / 6)) :
    (kl - SH) * (n / 6) ≤ ((A.filter IsU).card : ℚ) - F.card := by
  obtain ⟨h1, _⟩ := hB
  unfold kA at h1
  nlinarith

/-- `T` window (`S = T_A`, `F = {τ_def}` (TU) or `∅` (UU)):
`(1 - ρ_hi - SH)·q ≤ |T_A| - |F|` when `SH·q ≥ |F| + 1/3`. -/
theorem pos_T {SH : ℚ} {F : Finset ℕ} (hB : BoxReal n A m kl kh rl rh muh)
    (hSH : (F.card : ℚ) + 1 / 3 ≤ SH * (n / 6)) :
    (1 - rh - SH) * (n / 6) ≤ ((tts n ∩ A).card : ℚ) - F.card := by
  have := card_TA_ge hB
  nlinarith

/-! ## Split arithmetic (M4; Cell-Lemma (H2) obligations) -/

/-- An integer part: every `x ≥ 0` has some `N : ℕ` with `N ≤ x < N + 1`. -/
theorem exists_nat_floor (x : ℚ) (hx : 0 ≤ x) : ∃ N : ℕ, (N : ℚ) ≤ x ∧ x < N + 1 := by
  classical
  have hex : ∃ N : ℕ, x < N + 1 := by
    refine ⟨x.num.natAbs, ?_⟩
    have h1 : (x.num : ℚ) / x.den = x := Rat.num_div_den x
    have hd : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
    have hn : 0 ≤ x.num := Rat.num_nonneg.2 hx
    have h2 : ((x.num.natAbs : ℕ) : ℚ) = (x.num : ℚ) := by
      rw [Nat.cast_natAbs]; push_cast; exact abs_of_nonneg (by exact_mod_cast hn)
    have hn' : (0 : ℚ) ≤ x.num := by exact_mod_cast hn
    have : x ≤ (x.num : ℚ) := by
      calc x = (x.num : ℚ) / x.den := h1.symm
        _ ≤ x.num := div_le_self hn' hd
    rw [h2]; linarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using hx
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at this
    have e : ((Nat.find hex - 1 : ℕ) : ℚ) + 1 = (Nat.find hex : ℚ) := by
      rw [Nat.cast_sub (by omega)]; ring
    linarith

/-- **TU split.** `T0 = ⌊tq⌋` (`T0 ≤ tq < T0 + 1`), `t_act = T0 + 1`, `j_act = m + 1 - t_act`
(assumed `≥ 1`). With `j + t = muh`, `m ≤ muh q`: the non-`u*` bridges number `j_act - 1 < j q`,
the non-`τ_def` block elements number `t_act - 1 = T0 ≤ t q`, and `|block| = t_act ≤ t q + 1`. -/
theorem split_TU {q j t muh : ℚ} {m T0 : ℕ} (hT0 : (T0 : ℚ) ≤ t * q) (hT1 : t * q < T0 + 1)
    (hjt : j + t = muh) (hm : (m : ℚ) ≤ muh * q) (hsplit : T0 + 1 ≤ m) :
    ((m + 1 - (T0 + 1) - 1 : ℕ) : ℚ) < j * q ∧ ((T0 + 1 : ℕ) : ℚ) ≤ t * q + 1 := by
  refine ⟨?_, ?_⟩
  · have e : ((m + 1 - (T0 + 1) - 1 : ℕ) : ℚ) = (m : ℚ) - T0 - 1 := by
      rw [show m + 1 - (T0 + 1) - 1 = m - T0 - 1 by omega]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hmq : muh * q = j * q + t * q := by rw [← hjt]; ring
    rw [e]; linarith
  · push_cast; linarith

/-- **UU split.** `t_act = T0 = ⌊tq⌋`, `j_act = m + 1 - t_act` (assumed `≥ 2`): the free bridges
number `j_act - 2 < j q`, and the block has `t_act ≤ t q` elements. -/
theorem split_UU {q j t muh : ℚ} {m T0 : ℕ} (hT1 : t * q < T0 + 1)
    (hjt : j + t = muh) (hm : (m : ℚ) ≤ muh * q) (hsplit : T0 + 1 ≤ m) :
    ((m + 1 - T0 - 2 : ℕ) : ℚ) < j * q := by
  have e : ((m + 1 - T0 - 2 : ℕ) : ℚ) = (m : ℚ) - T0 - 1 := by
    rw [show m + 1 - T0 - 2 = m - T0 - 1 by omega]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hmq : muh * q = j * q + t * q := by rw [← hjt]; ring
  rw [e]; linarith

end Erdos883.Link
