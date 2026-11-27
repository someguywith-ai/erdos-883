import Erdos883.MidSoundB2

/-!
# Mid-range box soundness (F6), part B3: the real instance of a box

* `BCtx` : what the real side needs about an instance in a box `κ ≥ κ_lo`, `ρ_T ≤ ρ_hi`,
  `D ≤ d q`.
* `demand_box` : every real demand has `≥ q·Λ - (e + 1)` candidates, with `Λ = phiT (min d 2)` for
  `E`-demands and `Λ = phiX d ρ_hi t` (with the `T`-link term) for links, when the block has at
  most `t q + 1` elements.
* window (H1) facts for windows anchored at `κ_lo - SH` and `1 - ρ_hi - SH`.
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

/-- The instance context of a box. -/
structure BCtx (I : Iv) (mdl : Model) (n : ℕ) (A : Finset ℕ) (kl rh d : ℚ) : Prop where
  hC : IvConstsOK I
  hW5 : I.W ≤ 5
  hN1 : 4801 ≤ I.N1
  hN2 : I.N2 < 37182145
  hV : ModelValid I mdl
  hn : InIv I n
  hA : A ⊆ Icc 1 n
  hkl : kl * (n / 6) ≤ (kA A : ℚ)
  hkl0 : 1 / 20 ≤ kl
  hrh : (Rr n A : ℚ) ≤ rh * (n / 6)
  hD : (Dd n A : ℚ) ≤ d * (n / 6)
  hd0 : 0 ≤ d
  hd3 : d ≤ 3
  hTA : (1 - rh) * (n / 6) - 1 / 3 ≤ ((A.filter IsT).card : ℚ)

namespace BCtx

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

lemma hN1' (H : BCtx I mdl n A kl rh d) : 0 < I.N1 := by have := H.hN1; omega

lemma hq (H : BCtx I mdl n A kl rh d) : (0 : ℚ) < n / 6 := by
  have h1 := H.hN1; have h2 := H.hn.1
  have : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  positivity

lemma hq800 (H : BCtx I mdl n A kl rh d) : (800 : ℚ) ≤ n / 6 := by
  have h1 := H.hN1; have h2 := H.hn.1
  have : (4801 : ℚ) ≤ n := by exact_mod_cast (show 4801 ≤ n by omega)
  linarith

lemma hqq1 (H : BCtx I mdl n A kl rh d) : I.q1 ≤ (n : ℚ) / 6 := by
  unfold Iv.q1
  have : (I.N1 : ℚ) ≤ n := by exact_mod_cast H.hn.1
  linarith

lemma hqu (H : BCtx I mdl n A kl rh d) : 1 ≤ (n : ℚ) / 6 * I.u1 := by
  have hN1pos : (0 : ℚ) < I.N1 := by exact_mod_cast H.hN1'
  have hnN1 : (I.N1 : ℚ) ≤ n := by exact_mod_cast H.hn.1
  unfold Iv.u1; rw [show (n : ℚ) / 6 * (6 / I.N1) = n / I.N1 by field_simp]
  rw [le_div_iff₀ hN1pos]; linarith

lemma hu0 (H : BCtx I mdl n A kl rh d) : 0 < I.u1 := by
  unfold Iv.u1; have := H.hN1'; positivity

lemma hSH (H : BCtx I mdl n A kl rh d) : (4 : ℚ) ≤ 4 * I.u1 * (n / 6) := by
  have := SH_q H.hN1' H.hn.1 (n := n); unfold Iv.u1; linarith

/-- `w q ≥ 1` for a window of length `len ≥ (M + 2) u₁` with `M` cells. -/
lemma hw (H : BCtx I mdl n A kl rh d) {len : ℚ} {M : ℕ} (hM : 2 ≤ M)
    (hMw : ((M : ℚ) + 2) * I.u1 ≤ len) : 1 ≤ len / M * (n / 6) := by
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hqu := H.hqu
  have hu := H.hu0
  rw [div_mul_eq_mul_div, le_div_iff₀ hMpos, one_mul]
  have h1 : ((M : ℚ) + 2) * I.u1 * (n / 6) ≤ len * (n / 6) :=
    mul_le_mul_of_nonneg_right hMw H.hq.le
  have h2 : ((M : ℚ) + 2) * 1 ≤ ((M : ℚ) + 2) * (n / 6 * I.u1) :=
    mul_le_mul_of_nonneg_left hqu (by positivity)
  nlinarith

lemma hUsub (H : BCtx I mdl n A kl rh d) : A.filter IsU ⊆ uns n := by
  intro y hy
  rw [mem_filter] at hy
  rw [mem_uns]; exact ⟨H.hA hy.1, hy.2⟩

lemma hTsub (H : BCtx I mdl n A kl rh d) : A.filter IsT ⊆ tts n := by
  rw [filterT_eq H.hA]; exact inter_subset_left

lemma hk40 (H : BCtx I mdl n A kl rh d) : (40 : ℚ) ≤ kA A := by
  have := H.hkl; have := H.hq800; have := H.hkl0; nlinarith

/-- (H1) for a bridge window `(A ∩ U) ∖ F`, `|F| ≤ 2`, anchored at `κ_lo - SH`. -/
lemma bridge_H1 (H : BCtx I mdl n A kl rh d) {lo L : ℚ} (hL : lo + L = kl - 4 * I.u1)
    {F : Finset ℕ} (hF : F.card ≤ 2) {K : ℕ} (hK : K ≤ ((A.filter IsU) \ F).card) :
    ∀ r : ℕ, r < K → (fun s => mdl.QU (lo + s)) (L - ((K : ℚ) - 1 - r) / (n / 6))
      ≤ zwin ((A.filter IsU) \ F) K r := by
  intro r hr
  have hpos : (lo + L) * (n / 6) ≤ ((A.filter IsU).card : ℚ) - F.card := by
    rw [hL]
    have h1 := H.hkl
    have h2 := H.hSH
    have hF' : (F.card : ℚ) ≤ 2 := by exact_mod_cast hF
    unfold kA at h1
    nlinarith
  have h := zwin_H1 H.hUsub hK (qvalid_U H.hV H.hn) H.hq hpos r hr
  have e : ((K - 1 - r : ℕ) : ℚ) = (K : ℚ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [e] at h
  exact h

/-- (H1) for a `T` window `(A ∩ T) ∖ F`, `|F| ≤ 1`, anchored at `1 - ρ_hi - SH`. -/
lemma T_H1 (H : BCtx I mdl n A kl rh d) {lo L : ℚ} (hL : lo + L = 1 - rh - 4 * I.u1)
    {F : Finset ℕ} (hF : F.card ≤ 1) {K : ℕ} (hK : K ≤ ((A.filter IsT) \ F).card) :
    ∀ r : ℕ, r < K → (fun s => mdl.QT (lo + s)) (L - ((K : ℚ) - 1 - r) / (n / 6))
      ≤ zwin ((A.filter IsT) \ F) K r := by
  intro r hr
  have hpos : (lo + L) * (n / 6) ≤ ((A.filter IsT).card : ℚ) - F.card := by
    rw [hL]
    have h1 := H.hTA
    have h2 := H.hSH
    have hF' : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF
    nlinarith
  have h := zwin_H1 H.hTsub hK (qvalid_T H.hV H.hn) H.hq hpos r hr
  have e : ((K - 1 - r : ℕ) : ℚ) = (K : ℚ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [e] at h
  exact h

lemma rho_half (H : BCtx I mdl n A kl rh d) {x : ℕ} (hx : x ∈ A) : 1 / 2 ≤ rho5 x := by
  obtain ⟨h0, hn⟩ := pos_of_mem H.hA hx
  exact rho5_ge_half h0 (by have := H.hn.2; have := H.hN2; omega)

end BCtx

/-- An integer part (no `Nat.floor` in this environment). -/
lemma nat_floor_exists (x : ℚ) (hx : 0 ≤ x) : ∃ J : ℕ, (J : ℚ) ≤ x ∧ x < J + 1 := by
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  push_cast at h2
  have hf : 0 ≤ x.floor := by
    by_contra h
    push Not at h
    have h3 : x.floor + 1 ≤ 0 := by omega
    have : ((x.floor + 1 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h3
    push_cast at this
    linarith
  have e : ((x.floor.toNat : ℕ) : ℚ) = ((x.floor : ℤ) : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hf
  exact ⟨x.floor.toNat, by rw [e]; exact h1, by rw [e]; exact h2⟩

/-! ## Real demand bounds (box form) -/

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl rh d : ℚ}

/-- Every real demand has `≥ q Λ - (e + 1)` candidates (block of `≤ t q + 1` elements). -/
theorem demand_box (H : BCtx I mdl n A kl rh d) (t : ℚ) (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ)
    (hblk : (#blk : ℚ) ≤ t * (n / 6) + 1) (dd : ℕ) (hbA : b dd ∈ A ∧ b (dd + 1) ∈ A)
    (hodd : (IsT (b dd) ∨ IsU (b dd)) ∧ (IsT (b (dd + 1)) ∨ IsU (b (dd + 1))))
    (hU : tE ≤ dd → IsU (b dd) ∧ IsU (b (dd + 1))) :
    (n / 6 : ℚ) * (if dd < tE then phiT (min d 2) (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiX d rh t (rho5 (b dd)) (rho5 (b (dd + 1)))) - (I.e + 1) ≤
        #(demand A b tE blk dd) := by
  have hDE : (#(ens n \ A) : ℚ) ≤ d * (n / 6) :=
    le_trans (by exact_mod_cast card_ens_sdiff_le n A) H.hD
  have hD' : (Dd n A : ℚ) ≤ (d + 0) * (n / 6) := by rw [add_zero]; exact H.hD
  have h := demand_lb_e H.hC H.hn b tE blk H.hA hDE hD' H.hrh hblk (by norm_num) dd hbA hodd hU
  refine le_trans ?_ h
  have ha := rho5_nonneg (b dd)
  have hb := rho5_nonneg (b (dd + 1))
  have hq := H.hq
  unfold realLBe connLB linkLB
  split_ifs
  · rw [phiT_of_nonneg ha hb]; linarith
  · unfold phiX
    rw [max_eq_left ha, max_eq_left hb, sub_zero, max_comm, max_comm (_ - rh - t)]
    linarith

end Erdos883.MidSound
