import Erdos883.MidSoundS2
import Erdos883.LinkStrat
import Erdos883.LinkMid
import Erdos883.AsymZexc

/-!
# Mid-range soundness (F5), part S3: real strip strategies and their Hall lists

* `demand_phi` : every real demand has `≥ q·φ(ρ, ρ') - e` candidates (`φ = phiT` for `E`-demands,
  `phiB` for links; the `T`-link term is dropped).
* `map_pairs_fwd`, `map_pairs_rev` : pair lists along a socket sequence as framed lists.
* `goodList_of_base` : a `(e + Δ)`-good base list plus `t0 ≤ Δ` inserted demands ⇒ `GoodList`.
* `uu0Strat` : the dedicated UU0 strategy (bridge path `[u'] ++ IL(window) ++ [u*]`).
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

/-! ## Real demand bounds -/

theorem demand_phi {I : Iv} (hC : IvConstsOK I) {n : ℕ} (hn : InIv I n) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n) {d0 rh : ℚ} (hd2 : d0 ≤ 2) (hq : (0 : ℚ) < n / 6)
    (hD : (Dd n A : ℚ) ≤ d0 * (n / 6)) (hr : (Rr n A : ℚ) ≤ rh * (n / 6))
    (b : ℕ → ℕ) (tE : ℕ) (blk : Finset ℕ) (d : ℕ) (hbA : b d ∈ A ∧ b (d + 1) ∈ A)
    (hodd : (IsT (b d) ∨ IsU (b d)) ∧ (IsT (b (d + 1)) ∨ IsU (b (d + 1))))
    (hU : tE ≤ d → IsU (b d) ∧ IsU (b (d + 1))) :
    (n / 6 : ℚ) * (if d < tE then phiT d0 (rho5 (b d)) (rho5 (b (d + 1)))
      else phiB d0 (rho5 (b d)) (rho5 (b (d + 1)))) - I.e ≤ #(demand A b tE blk d) := by
  have hDE : (#(ens n \ A) : ℚ) ≤ d0 * (n / 6) :=
    le_trans (by exact_mod_cast card_ens_sdiff_le n A) hD
  have hD' : (Dd n A : ℚ) ≤ (d0 + 0) * (n / 6) := by rw [add_zero]; exact hD
  have hblk : (#blk : ℚ) ≤ ((#blk : ℚ) / (n / 6)) * (n / 6) + 0 := by
    rw [div_mul_cancel₀ _ hq.ne', add_zero]
  have h := demand_lb_e hC hn b tE blk hA hDE hD' hr hblk le_rfl d hbA hodd hU
  refine le_trans ?_ h
  have ha := rho5_nonneg (b d)
  have hb := rho5_nonneg (b (d + 1))
  unfold realLBe connLB linkLB
  split_ifs
  · rw [phiT_of_nonneg ha hb, min_eq_left hd2]
  · have e1 : phiB d0 (rho5 (b d)) (rho5 (b (d + 1))) ≤
        max 0 (3 * (rho5 (b d) * rho5 (b (d + 1))) - d0 - 0) +
        max 0 (rho5 (b d) * rho5 (b (d + 1)) - rh - (#blk : ℚ) / (n / 6)) := by
      unfold phiB
      rw [max_eq_left ha, max_eq_left hb, sub_zero, max_comm]
      exact le_add_of_nonneg_right (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left e1 hq.le
    linarith

/-! ## Pair lists along socket sequences -/

lemma map_pairs_fwd (φ : ℚ → ℚ → ℚ) (f P : ℕ → ℚ) (L : ℕ) (h : ∀ i ≤ L, f i = P i) :
    (List.range L).map (fun i => φ (f i) (f (i + 1))) =
      (List.range L).map (fun i => φ (P i) (P (i + 1))) := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [h i (by omega), h (i + 1) (by omega)]

lemma map_pairs_rev (φ : ℚ → ℚ → ℚ) (hsym : ∀ a b, φ a b = φ b a) (f P : ℕ → ℚ) (L : ℕ)
    (h : ∀ i ≤ L, f i = P (L - i)) :
    (List.range L).map (fun i => φ (f i) (f (i + 1))) =
      ((List.range L).map (fun i => φ (P i) (P (i + 1)))).reverse := by
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [h i (by omega), h (i + 1) (by omega), hsym, show L - 1 - i + 1 = L - i by omega,
    show L - (i + 1) = L - 1 - i by omega]

/-! ## From a good base to `GoodList` -/

theorem goodList_of_base {m t0 : ℕ} (ht0 : t0 ≤ m) {X : ℕ → Finset ℕ} {Λ : ℕ → ℚ}
    {q err Δ I0 : ℚ} (herr : 0 ≤ err) (hΔ : 0 ≤ Δ)
    (hℓ : ∀ d < m, q * Λ d - err ≤ (X d).card)
    (hbase : DGood (err + Δ)
      ((((List.range (m - t0)).map (fun i => Λ (t0 + i)) : List ℚ) : Multiset ℚ).map (q * ·)))
    (hins : ∀ d < t0, I0 ≤ q * Λ d - err) (hS : (t0 : ℚ) ≤ Δ) (hSI : (t0 : ℚ) ≤ I0) :
    GoodList m (fun d => (X d).card) := by
  classical
  have hg := hbase.map_sub (σ := err) (by linarith)
  rw [Multiset.map_map, Multiset.map_coe, List.map_map,
    show err + Δ - err = Δ by ring] at hg
  refine goodList_of_split (ℓ := fun d => q * Λ d - err) (P := fun d => t0 ≤ d) (Δ := Δ) (I0 := I0)
    (S := t0) hℓ ?_ ?_ ?_ hS hSI
  · intro v
    have hdich := dichotomy_of_dgood hg v
    have hle : ((range m).filter (fun d => t0 ≤ d ∧ q * Λ d - err ≤ v)).card ≤
        ((range (m - t0)).filter (fun k => (((fun l => max 0 (l - err)) ∘ fun x => q * x) ∘
          fun i => Λ (t0 + i)) k < (v : ℚ) + 1)).card := by
      apply card_le_card_of_injOn (fun d => d - t0)
      · intro d hd
        rw [coe_filter] at hd
        obtain ⟨hdm, hd1, hdv⟩ := hd
        rw [coe_filter]
        refine ⟨mem_range.2 (show d - t0 < m - t0 by rw [mem_range] at hdm; omega), ?_⟩
        simp only [Function.comp, show t0 + (d - t0) = d by omega]
        have : (0 : ℚ) ≤ v := Nat.cast_nonneg _
        rw [max_lt_iff]; constructor <;> linarith
      · intro d hd d' hd' h
        rw [coe_filter] at hd hd'
        obtain ⟨-, h1, -⟩ := hd
        obtain ⟨-, h1', -⟩ := hd'
        have h' : d - t0 = d' - t0 := h
        omega
    rcases hdich with h0 | hlt
    · left; exact Nat.le_zero.1 (hle.trans (le_of_eq h0))
    · right
      have h3 : (((range m).filter (fun d => t0 ≤ d ∧ q * Λ d - err ≤ v)).card : ℚ) ≤
          ((range (m - t0)).filter (fun k => (((fun l => max 0 (l - err)) ∘ fun x => q * x) ∘
          fun i => Λ (t0 + i)) k < (v : ℚ) + 1)).card := by exact_mod_cast hle
      linarith
  · intro d hd hnot
    exact hins d (by omega)
  · have hsub : (range m).filter (fun d => ¬ t0 ≤ d) ⊆ range t0 := by
      intro d hd
      rw [mem_filter, mem_range] at hd
      rw [mem_range]; omega
    exact (card_le_card hsub).trans (by simp)


lemma map_range_add (f : ℕ → ℚ) (a : ℕ) : ∀ b : ℕ,
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun i => f (a + i))
  | 0 => by simp
  | b + 1 => by
    rw [← add_assoc, List.range_succ, List.map_append, map_range_add f a b, List.range_succ,
      List.map_append, List.append_assoc]
    simp

/-! ## The instance context of a strip sub-box -/

/-- Everything the real side needs about an instance in a strip sub-box
`κ ∈ [kl, kh]`, `ρ_T ∈ [rl, rh]` with penalty `d`, and the cell numbers `Mb, Mt`. -/
structure SCtx (I : Iv) (mdl : Model) (n : ℕ) (A : Finset ℕ) (kl kh rl rh d : ℚ) (Mb Mt : ℕ) :
    Prop where
  hC : IvConstsOK I
  hW5 : I.W ≤ 5
  hN1 : 0 < I.N1
  hN2 : I.N2 < 37182145
  hV : ModelValid I mdl
  hn : InIv I n
  hA : A ⊆ Icc 1 n
  hkl : kl * (n / 6) ≤ (kA A : ℚ)
  hkh : (kA A : ℚ) ≤ kh * (n / 6)
  hrl : rl * (n / 6) ≤ (Rr n A : ℚ)
  hrh : (Rr n A : ℚ) ≤ rh * (n / 6)
  hD : (Dd n A : ℚ) ≤ d * (n / 6)
  hd0 : 0 ≤ d
  hd2 : d ≤ 2
  hTA : (1 - rh) * (n / 6) - 1 / 3 ≤ ((tts n ∩ A).card : ℚ)
  hMb : 2 ≤ Mb
  hMbw : (Mb : ℚ) + 2 ≤ kh * I.q1
  hMt : 2 ≤ Mt
  hMtw : (Mt : ℚ) + 2 ≤ (1 - rl) * I.q1

namespace SCtx

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

lemma hq (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : (0 : ℚ) < n / 6 := by
  have h1 := H.hN1; have h2 := H.hn.1
  have : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  positivity

lemma hqq1 (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : I.q1 ≤ (n : ℚ) / 6 := by
  unfold Iv.q1
  have : (I.N1 : ℚ) ≤ n := by exact_mod_cast H.hn.1
  linarith

lemma hqu (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : 1 ≤ (n : ℚ) / 6 * I.u1 := by
  have hN1pos : (0 : ℚ) < I.N1 := by exact_mod_cast H.hN1
  have hnN1 : (I.N1 : ℚ) ≤ n := by exact_mod_cast H.hn.1
  unfold Iv.u1; rw [show (n : ℚ) / 6 * (6 / I.N1) = n / I.N1 by field_simp]
  rw [le_div_iff₀ hN1pos]; linarith

lemma hu0 (_H : SCtx I mdl n A kl kh rl rh d Mb Mt) : 0 ≤ I.u1 := by unfold Iv.u1; positivity

lemma hSH (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : (4 : ℚ) ≤ 4 * I.u1 * (n / 6) := by
  have := SH_q H.hN1 H.hn.1 (n := n); unfold Iv.u1; linarith

lemma hkh0 (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : 0 < kh := by
  have h := H.hMbw
  have hq1 : 0 < I.q1 := by unfold Iv.q1; have := H.hN1; positivity
  have : (0 : ℚ) < kh * I.q1 := by have : (0 : ℚ) ≤ Mb := Nat.cast_nonneg _; linarith
  exact pos_of_mul_pos_left this hq1.le

lemma hrl1 (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : 0 < 1 - rl := by
  have h := H.hMtw
  have hq1 : 0 < I.q1 := by unfold Iv.q1; have := H.hN1; positivity
  have : (0 : ℚ) < (1 - rl) * I.q1 := by have : (0 : ℚ) ≤ Mt := Nat.cast_nonneg _; linarith
  exact pos_of_mul_pos_left this hq1.le

/-- `w q ≥ 1` for a window of length `len` with `M` cells, `(M+2) ≤ len q₁`. -/
lemma hw (H : SCtx I mdl n A kl kh rl rh d Mb Mt) {len : ℚ} {M : ℕ} (hM : 2 ≤ M)
    (hMw : (M : ℚ) + 2 ≤ len * I.q1) : 1 ≤ len / M * (n / 6) := by
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq1 : 0 < I.q1 := by unfold Iv.q1; have := H.hN1; positivity
  have hlen : 0 ≤ len := by
    by_contra h; push Not at h
    have : len * I.q1 < 0 := mul_neg_of_neg_of_pos h hq1
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hMpos, one_mul]
  have := mul_le_mul_of_nonneg_left H.hqq1 hlen
  linarith

lemma hTAle (H : SCtx I mdl n A kl kh rl rh d Mb Mt) :
    ((A.filter IsT).card : ℚ) ≤ (1 - rl) * (n / 6) + 1 / 2 := by
  rw [filterT_eq H.hA]
  have h := card_TA n A
  have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
  push_cast at this
  have := card_T_le n
  have := H.hrl
  nlinarith

lemma hUsub (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : A.filter IsU ⊆ uns n := by
  intro y hy
  rw [mem_filter] at hy
  rw [mem_uns]; exact ⟨H.hA hy.1, hy.2⟩

lemma hTsub (H : SCtx I mdl n A kl kh rl rh d Mb Mt) : A.filter IsT ⊆ tts n := by
  rw [filterT_eq H.hA]; exact inter_subset_left

/-- (H1) for a bridge window `(A ∩ U) ∖ F`, `|F| ≤ 2`, in the model window
`[kl - SH - kh, kl - SH]`. -/
lemma bridge_H1 (H : SCtx I mdl n A kl kh rl rh d Mb Mt) {bwin : ℚ × ℚ}
    (hb1 : bwin.1 = kl - 4 * I.u1 - kh) (hb2 : bwin.2 = kl - 4 * I.u1) {F : Finset ℕ}
    (hF : F.card ≤ 2) {K : ℕ} (hK : K ≤ ((A.filter IsU) \ F).card) :
    ∀ r : ℕ, r < K → (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) - ((K : ℚ) - 1 - r) / (n / 6))
      ≤ zwin ((A.filter IsU) \ F) K r := by
  intro r hr
  have hpos : (bwin.1 + (bwin.2 - bwin.1)) * (n / 6) ≤ ((A.filter IsU).card : ℚ) - F.card := by
    rw [add_sub_cancel, hb2]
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

/-- (H1) for a `T` window `(A ∩ T) ∖ F`, `|F| ≤ 1`, in the model window
`[rl - rh - SH, 1 - rh - SH]`. -/
lemma T_H1 (H : SCtx I mdl n A kl kh rl rh d Mb Mt) {twin : ℚ × ℚ}
    (ht1 : twin.1 = rl - rh - 4 * I.u1) (ht2 : twin.2 = 1 - rh - 4 * I.u1) {F : Finset ℕ}
    (hF : F.card ≤ 1) {K : ℕ} (hK : K ≤ ((A.filter IsT) \ F).card) :
    ∀ r : ℕ, r < K → (fun s => mdl.QT (twin.1 + s)) ((twin.2 - twin.1) - ((K : ℚ) - 1 - r) / (n / 6))
      ≤ zwin ((A.filter IsT) \ F) K r := by
  intro r hr
  have hpos : (twin.1 + (twin.2 - twin.1)) * (n / 6) ≤ ((A.filter IsT).card : ℚ) - F.card := by
    rw [add_sub_cancel, ht2, filterT_eq H.hA]
    have h1 := H.hTA
    have h2 := H.hSH
    have hF' : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF
    nlinarith
  have h := zwin_H1 H.hTsub hK (qvalid_T H.hV H.hn) H.hq hpos r hr
  have e : ((K - 1 - r : ℕ) : ℚ) = (K : ℚ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [e] at h
  exact h

lemma rho_half (H : SCtx I mdl n A kl kh rl rh d Mb Mt) {x : ℕ} (hx : x ∈ A) : 1 / 2 ≤ rho5 x := by
  obtain ⟨h0, hn⟩ := pos_of_mem H.hA hx
  exact rho5_ge_half h0 (by have := H.hn.2; have := H.hN2; omega)

end SCtx

end Erdos883.MidSound
