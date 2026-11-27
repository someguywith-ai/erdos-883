import Erdos883.AsymSoundS

/-!
# Asymptotic soundness (G1), part SW: strip soundness for any `W`

F5's strip argument (`MidSoundS3`–`S8`) needs `W ≤ 5` only through `LinkMid.partner_TU/UU`
(`thr34_ok`).  For `n ≥ 1,616,615` we have `W = 6`.  Here:
* `thr_ivW`, `partner_TUW`, `partner_UUW`: the defect partners for any `W`, since
  `THR·q ≥ thrc = 2^{max(5,W)} + 2 ≥ 2^W + 2`;
* `SCtxW` (= F5's `SCtx` without the field `W ≤ 5`) and verbatim copies of F5's `strip_TU`,
  `strip_UU0`, `strip_UU` and of the assembly (`stripSound_ivW`), with the partner calls replaced.
The proof texts are F5's.
-/

namespace Erdos883.AsymSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound

lemma thr_ivW {I : Iv} (hN1 : 0 < I.N1) {n : ℕ} (hn : InIv I n) :
    2 ^ I.W / 2 ≤ I.THR * (n / 6) ∧ 2 / 3 * 2 ^ I.W + 5 / 3 ≤ I.THR * (n / 6) := by
  have hN : (0 : ℚ) < I.N1 := by exact_mod_cast hN1
  have hnN : (I.N1 : ℚ) ≤ n := by exact_mod_cast hn.1
  have e : I.THR * (n / 6) = (I.thrc : ℚ) * (n / I.N1) := by
    unfold Iv.THR Iv.u1; field_simp
  have h1 : (1 : ℚ) ≤ n / I.N1 := by rw [le_div_iff₀ hN]; linarith
  have h2 : (2 : ℚ) ^ I.W + 2 ≤ I.thrc := by
    unfold Iv.thrc; push_cast
    have : (2 : ℚ) ^ I.W ≤ 2 ^ max 5 I.W := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    linarith
  have h3 : (0 : ℚ) ≤ 2 ^ I.W := by positivity
  have h4 : (I.thrc : ℚ) ≤ I.thrc * (n / I.N1) := by
    have : (0 : ℚ) ≤ I.thrc := by positivity
    nlinarith
  rw [e]
  constructor <;> linarith

theorem partner_TUW {I : Iv} (hC : IvConstsOK I) (hN1 : 0 < I.N1)
    {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) {A : Finset ℕ} {u : ℕ}
    (huA : u ∈ A) (hA : A ⊆ Icc 1 n) (hu : IsU u) {rs x rh : ℚ} (hrs : rs ≤ rho5 u)
    (hr : (Rr n A : ℚ) ≤ rh * (n / 6)) (hsur : I.THR < rs - mdl.FT x - rh) :
    ∃ τ ∈ A, IsT τ ∧ Nat.Coprime u τ ∧ x ≤ rho5 τ := by
  obtain ⟨hu0, hun⟩ := pos_of_mem hA huA
  have hn0 : 0 < n := by have := hn.1; omega
  exact tu_partner_exists hu0 (coprime6_of_U hu) hrs (omega_of_iv hC hn hu0 hun)
    (mass_T hV hn x) hr hsur (thr_ivW hN1 hn).1 hn0

theorem partner_UUW {I : Iv} (hC : IvConstsOK I) (hN1 : 0 < I.N1)
    {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n) {A : Finset ℕ} {u : ℕ}
    (huA : u ∈ A) (hA : A ⊆ Icc 1 n) {rs y kl : ℚ} (hrs : rs ≤ rho5 u)
    (hk : kl * (n / 6) ≤ (kA A : ℚ)) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - rs)) :
    ∃ v ∈ A, IsU v ∧ v ≠ u ∧ Nat.Coprime u v ∧ y ≤ rho5 v := by
  obtain ⟨hu0, hun⟩ := pos_of_mem hA huA
  have hn0 : 0 < n := by have := hn.1; omega
  exact uu_partner_exists hA hu0 hrs (omega_of_iv hC hn hu0 hun) (mass_U hV hn y) hk hsur
    (thr_ivW hN1 hn).2 hn0

/-! ## The instance context of a strip sub-box -/

/-- Everything the real side needs about an instance in a strip sub-box
`κ ∈ [kl, kh]`, `ρ_T ∈ [rl, rh]` with penalty `d`, and the cell numbers `Mb, Mt`. -/
structure SCtxW (I : Iv) (mdl : Model) (n : ℕ) (A : Finset ℕ) (kl kh rl rh d : ℚ) (Mb Mt : ℕ) :
    Prop where
  hC : IvConstsOK I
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

namespace SCtxW

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

lemma hq (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : (0 : ℚ) < n / 6 := by
  have h1 := H.hN1; have h2 := H.hn.1
  have : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  positivity

lemma hqq1 (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : I.q1 ≤ (n : ℚ) / 6 := by
  unfold Iv.q1
  have : (I.N1 : ℚ) ≤ n := by exact_mod_cast H.hn.1
  linarith

lemma hqu (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : 1 ≤ (n : ℚ) / 6 * I.u1 := by
  have hN1pos : (0 : ℚ) < I.N1 := by exact_mod_cast H.hN1
  have hnN1 : (I.N1 : ℚ) ≤ n := by exact_mod_cast H.hn.1
  unfold Iv.u1; rw [show (n : ℚ) / 6 * (6 / I.N1) = n / I.N1 by field_simp]
  rw [le_div_iff₀ hN1pos]; linarith

lemma hu0 (_H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : 0 ≤ I.u1 := by unfold Iv.u1; positivity

lemma hSH (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : (4 : ℚ) ≤ 4 * I.u1 * (n / 6) := by
  have := SH_q H.hN1 H.hn.1 (n := n); unfold Iv.u1; linarith

lemma hkh0 (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : 0 < kh := by
  have h := H.hMbw
  have hq1 : 0 < I.q1 := by unfold Iv.q1; have := H.hN1; positivity
  have : (0 : ℚ) < kh * I.q1 := by have : (0 : ℚ) ≤ Mb := Nat.cast_nonneg _; linarith
  exact pos_of_mul_pos_left this hq1.le

lemma hrl1 (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : 0 < 1 - rl := by
  have h := H.hMtw
  have hq1 : 0 < I.q1 := by unfold Iv.q1; have := H.hN1; positivity
  have : (0 : ℚ) < (1 - rl) * I.q1 := by have : (0 : ℚ) ≤ Mt := Nat.cast_nonneg _; linarith
  exact pos_of_mul_pos_left this hq1.le

/-- `w q ≥ 1` for a window of length `len` with `M` cells, `(M+2) ≤ len q₁`. -/
lemma hw (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) {len : ℚ} {M : ℕ} (hM : 2 ≤ M)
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

lemma hTAle (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) :
    ((A.filter IsT).card : ℚ) ≤ (1 - rl) * (n / 6) + 1 / 2 := by
  rw [filterT_eq H.hA]
  have h := card_TA n A
  have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
  push_cast at this
  have := card_T_le n
  have := H.hrl
  nlinarith

lemma hUsub (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : A.filter IsU ⊆ uns n := by
  intro y hy
  rw [mem_filter] at hy
  rw [mem_uns]; exact ⟨H.hA hy.1, hy.2⟩

lemma hTsub (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) : A.filter IsT ⊆ tts n := by
  rw [filterT_eq H.hA]; exact inter_subset_left

/-- (H1) for a bridge window `(A ∩ U) ∖ F`, `|F| ≤ 2`, in the model window
`[kl - SH - kh, kl - SH]`. -/
lemma bridge_H1 (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) {bwin : ℚ × ℚ}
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
lemma T_H1 (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) {twin : ℚ × ℚ}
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

lemma rho_half (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) {x : ℕ} (hx : x ∈ A) : 1 / 2 ≤ rho5 x := by
  obtain ⟨h0, hn⟩ := pos_of_mem H.hA hx
  exact rho5_ge_half h0 (by have := H.hn.2; have := H.hN2; omega)

end SCtxW

variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The TU strip strategy.** -/
theorem strip_TUW (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) {bwin twin : ℚ × ℚ}
    (hb1 : bwin.1 = kl - 4 * I.u1 - kh) (hb2 : bwin.2 = kl - 4 * I.u1)
    (ht1 : twin.1 = rl - rh - 4 * I.u1) (ht2 : twin.2 = 1 - rh - 4 * I.u1)
    {m t : ℕ} (htpos : 1 ≤ t) (htm : t ≤ m) (hjk : m + 1 - t ≤ kA A) (hj3 : 3 ≤ m + 1 - t)
    (htT : t ≤ (A.filter IsT).card)
    {x : ℚ} (hx0 : 0 ≤ x) (hsur : I.THR < mdl.QU kl - mdl.FT x - rh) (o : Bool)
    (hslack : 0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩
      (mdl.QU kl) x o bwin (some twin) d 0 false) I.u1 I.e)
    (hI0 : 1 + (I.e : ℚ) ≤ (n / 6) * (1 / 2 - d)) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  set j := m + 1 - t with hjdef
  have hk1 : 1 ≤ kA A := by omega
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hk1; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨τd, hτA, hτT, hcop, hxτ⟩ :=
    partner_TUW H.hC H.hN1 H.hV H.hn huA.1 hA huA.2 hrs H.hrh hsur
  have hτTA : τd ∈ A.filter IsT := mem_filter.2 ⟨hτA, hτT⟩
  set BW := (A.filter IsU) \ {ustar} with hBWdef
  set TB := (A.filter IsT) \ {τd} with hTBdef
  have hBWc : BW.card = kA A - 1 := card_UA_erase hne
  have hTBc : TB.card = (A.filter IsT).card - 1 := by
    rw [hTBdef, card_sdiff_of_subset (singleton_subset_iff.2 hτTA), card_singleton]
  have hBW : j - 1 ≤ BW.card := by omega
  have hTB : t - 1 ≤ TB.card := by omega
  set S := tuStrat (A := A) (m := m) hne τd t j o htpos (by omega) (by omega) hτA hτT hcop hBW hTB with hS
  have hwS : S.w = tuW BW ustar j := rfl
  have hτS : S.τ = tuTau TB τd t o := rfl
  refine Or.inl ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
  set b := bTU t S.τ S.w with hb
  have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (t ≤ i → IsU (b i)) := by
    intro i hi
    rw [hb]; unfold bTU
    by_cases h : i < t
    · rw [if_pos h]
      exact ⟨S.hτA i h, Or.inl (S.hτT i h), fun h' => absurd h' (not_le.2 h)⟩
    · rw [if_neg h]
      exact ⟨S.hwA _ (by show i - t < j; omega), Or.inr (S.hwU _ (by show i - t < j; omega)),
        fun _ => S.hwU _ (by show i - t < j; omega)⟩
  set Λ : ℕ → ℚ := fun dd => if dd < t then phiT d (rho5 (b dd)) (rho5 (b (dd + 1)))
    else phiB d (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
  have hℓ : ∀ dd < m, (n / 6 : ℚ) * Λ dd - I.e ≤ (S.demands dd).card := by
    intro dd hdd
    have h1 := hcls dd (by omega)
    have h2 := hcls (dd + 1) (by omega)
    exact demand_phi H.hC H.hn hA H.hd2 hq H.hD H.hrh b t (block t S.τ) dd ⟨h1.1, h2.1⟩
      ⟨h1.2.1, h2.2.1⟩ (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
  -- the windows and the sockets
  set zB := zwin BW (j - 1) with hzB
  set zT := zwin TB (t - 1) with hzT
  have hbw : ∀ i, t ≤ i → b i = S.w (i - t) := fun i hi => by
    rw [hb]; unfold bTU; rw [if_neg (by omega)]
  have hbτ : ∀ i, i < t → b i = S.τ i := fun i hi => by
    rw [hb]; unfold bTU; rw [if_pos hi]
  have hw0 : rho5 (b t) = zB (j - 1 - 1) := by
    rw [hbw t le_rfl, Nat.sub_self, hwS, tu_w_zero (by omega), hzB, zwin_eq_wget]
    congr 2
  have hbB : ∀ i ≤ j - 1, rho5 (b (t + i)) =
      fpath (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1)) (j - 1 - i) := by
    intro i hi
    rw [hbw (t + i) (by omega), show t + i - t = i by omega, hwS]
    unfold fpath
    by_cases hi1 : i = j - 1
    · rw [if_pos (by omega), hi1, show j - 1 = j - 1 from rfl, tu_w_last (by omega)]
    · rw [if_neg (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by omega), tu_w_zero (by omega), hzB, zwin_eq_wget]
        congr 2
      · rw [if_pos (by omega), tu_w_mid (by omega) (by omega), hzB, zwin_eq_wget]
        congr 3
        omega
  have hTfwd : ∀ i ≤ t, o = false → rho5 (b i) =
      fpath (rho5 τd) zT (t - 1) (zB (j - 1 - 1)) i := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t
    · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_pos rfl]
      · rw [tu_τ_pos (by omega), if_neg hi0, if_pos (by omega), hzT, zwin_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ t, o = true → rho5 (b i) =
      fpath (zB (j - 1 - 1)) zT (t - 1) (rho5 τd) (t - i) := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t
    · subst hit; rw [hw0, Nat.sub_self, if_pos rfl]
    · rw [hbτ i (by omega), hτS]
      by_cases hi0 : i = 0
      · subst hi0; rw [tu_τ_zero, if_neg (by omega), if_neg (by omega)]
      · rw [tu_τ_pos (by omega), if_neg (by omega), if_pos (by omega), hzT, zwin_eq_wget, ho]
        unfold ori
        simp only [if_true]
        congr 3
        omega
  -- the bridge list
  have hBlist : ((List.range (j - 1)).map (fun i => Λ (t + i)) : Multiset ℚ) =
      ((framedLBs (phiB d) (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1)) : List ℚ) : Multiset ℚ) := by
    have e1 : (List.range (j - 1)).map (fun i => Λ (t + i)) =
        (List.range (j - 1)).map (fun i => phiB d (rho5 (b (t + i))) (rho5 (b (t + (i + 1))))) := by
      apply List.map_congr_left
      intro i hi
      simp only [hΛ]
      rw [if_neg (by omega)]
      rfl
    rw [e1, map_pairs_rev (phiB d) (phiB_symm d) (fun i => rho5 (b (t + i)))
      (fpath (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1))) (j - 1) hbB,
      framedLBs_eq_flb _ _ _ (by omega), show j - 1 - 1 + 1 = j - 1 by omega, Multiset.coe_reverse]
    rfl
  have hsplit : (List.range m).map Λ =
      (List.range t).map Λ ++ (List.range (j - 1)).map (fun i => Λ (t + i)) := by
    rw [← map_range_add]; congr 2; omega
  -- the model
  have hbwin : bwin.1 < bwin.2 := by rw [hb1, hb2]; linarith [H.hkh0]
  have htwin : twin.1 < twin.2 := by rw [ht1, ht2]; linarith [H.hrl1]
  have hQU := H.hV.1
  have hQT := H.hV.2.2.1
  have hrs0 : 0 ≤ mdl.QU kl := hQU kl
  have hmod := bw_TU_eq mdl I.u1 I.THR Mb Mt (mdl.QU kl) x o bwin twin d hbwin htwin H.hMb H.hMt
    hQU hQT hrs0 hx0
  rw [hmod] at hslack
  have hLB : bwin.2 - bwin.1 = kh := by rw [hb1, hb2]; ring
  have hLT : twin.2 - twin.1 = 1 - rl := by rw [ht1, ht2]; ring
  have hMbpos : (0 : ℚ) < Mb := by exact_mod_cast (show 0 < Mb by have := H.hMb; omega)
  have hMtpos : (0 : ℚ) < Mt := by exact_mod_cast (show 0 < Mt by have := H.hMt; omega)
  have hwB : 1 ≤ (bwin.2 - bwin.1) / Mb * (n / 6) := by rw [hLB]; exact H.hw H.hMb H.hMbw
  have hwT : 1 ≤ (twin.2 - twin.1) / Mt * (n / 6) := by rw [hLT]; exact H.hw H.hMt H.hMtw
  have hLBe : (Mb : ℚ) * ((bwin.2 - bwin.1) / Mb) = bwin.2 - bwin.1 := by field_simp
  have hLTe : (Mt : ℚ) * ((twin.2 - twin.1) / Mt) = twin.2 - twin.1 := by field_simp
  have hD : 2 * ((bwin.2 - bwin.1) / Mb) + (twin.2 - twin.1) / Mt ≤
      2 * (bwin.2 - bwin.1) / Mb + (twin.2 - twin.1) / Mt := le_of_eq (by ring)
  have hxB := H.bridge_H1 hb1 hb2 (F := {ustar}) (by simp) (K := j - 1) hBW
  have hNB : ((j - 1 : ℕ) : ℚ) ≤ (bwin.2 - bwin.1) * (n / 6) := by
    rw [hLB]
    have h1 : ((j - 1 : ℕ) : ℚ) + 1 ≤ kA A := by exact_mod_cast (show j - 1 + 1 ≤ kA A by omega)
    have := H.hkh
    linarith
  have hbend : cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb) (Mb - 1) ≤
      zB (j - 1 - 1) := by
    refine le_trans ?_ (hxB (j - 1 - 1) (by omega))
    unfold cellVal
    apply H.hV.2.1
    have c1 : ((j - 1 - 1 : ℕ) : ℚ) = ((j - 1 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [c1]
    simp only [sub_self, zero_div, sub_zero]
    have c2 : ((Mb - 1 : ℕ) : ℚ) = (Mb : ℚ) - 1 := by
      rw [Nat.cast_sub (by have := H.hMb; omega)]; simp
    rw [c2]
    have hw0' : 0 ≤ (bwin.2 - bwin.1) / Mb := by rw [hLB]; exact div_nonneg H.hkh0.le hMbpos.le
    nlinarith
  rcases Nat.lt_or_ge t 2 with ht1' | ht2'
  · -- `t = 1`: bridge (B) + inserted pad
    have ht1e : t = 1 := by omega
    have key := core_B (φT := phiT d) (GT := fun s => mdl.QT (twin.1 + s)) (phiB_mono d) (phiB_symm d)
      (monoShift H.hV.2.1 bwin.1) hq hwB hwT H.hMb H.hMt hLBe
      (NB := j - 1) (by omega) hNB zB hxB hrs o hD hqu he0 hslack
    refine goodList_of_base (t0 := 1) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 22) hℓ ?_ ?_
      (by norm_num) (I0 := (n / 6 : ℚ) * (1 / 2 - d) - I.e) (by push_cast; linarith)
    · have e1 : (List.range (m - 1)).map (fun i => Λ (1 + i)) =
          (List.range (j - 1)).map (fun i => Λ (t + i)) := by
        rw [ht1e, show m - 1 = j - 1 by omega]
      rw [e1, hBlist]
      rwa [show (n / 6 : ℚ) * 0 + I.e + 22 = I.e + 22 by ring] at key
    · intro dd hdd
      have hdd0 : dd = 0 := by omega
      subst hdd0
      have hΛ0 : Λ 0 = phiT d (rho5 (b 0)) (rho5 (b 1)) := by
        simp only [hΛ]; rw [if_pos (by omega)]
      have hb0 : rho5 (b 0) = rho5 τd := by rw [hbτ 0 (by omega), hτS, tu_τ_zero]
      have hh1 : 1 / 2 ≤ rho5 (b 0) := by rw [hb0]; exact H.rho_half hτA
      have hh2 : 1 / 2 ≤ rho5 (b 1) := H.rho_half (hcls 1 (by omega)).1
      rw [hΛ0, phiT_of_nonneg (rho5_nonneg _) (rho5_nonneg _)]
      have : (1 / 4 : ℚ) ≤ rho5 (b 0) * rho5 (b 1) := by nlinarith
      have := mul_le_mul_of_nonneg_left this hq.le
      nlinarith
  · -- `t ≥ 2`: bridge (B) + block (F)
    have hxT := H.T_H1 ht1 ht2 (F := {τd}) (by simp) (K := t - 1) hTB
    have hNT : ((t - 1 : ℕ) : ℚ) ≤ (twin.2 - twin.1) * (n / 6) + 1 := by
      rw [hLT]
      have h1 := H.hTAle
      have h2 : ((t - 1 : ℕ) : ℚ) + 1 ≤ (A.filter IsT).card := by
        exact_mod_cast (show t - 1 + 1 ≤ (A.filter IsT).card by omega)
      linarith
    have key := core_BF (phiB_mono d) (phiB_symm d) (phiT_mono d) (phiT_symm d)
      (monoShift H.hV.2.1 bwin.1)
      (monoShift H.hV.2.2.2.1 twin.1)
      hq hwB hwT H.hMb H.hMt hLBe hLTe (NB := j - 1) (NT := t - 1) (by omega) hNB (by omega) hNT
      zB hxB zT hxT hrs hxτ hbend o hD hqu he0 hslack
    have hTlist : ((List.range t).map Λ : Multiset ℚ) =
        ((realT (phiT d) (rho5 τd) zT (t - 1) (zB (j - 1 - 1)) o : List ℚ) : Multiset ℚ) := by
      have e1 : (List.range t).map Λ =
          (List.range t).map (fun i => phiT d (rho5 (b i)) (rho5 (b (i + 1)))) := by
        apply List.map_congr_left
        intro i hi
        simp only [hΛ]
        rw [if_pos (List.mem_range.1 hi)]
      rw [e1]
      unfold realT
      cases o
      · simp only [Bool.false_eq_true, if_false]
        rw [map_pairs_fwd (phiT d) (fun i => rho5 (b i))
          (fpath (rho5 τd) zT (t - 1) (zB (j - 1 - 1))) t (fun i hi => hTfwd i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show t - 1 + 1 = t by omega]
        rfl
      · simp only [if_true]
        rw [map_pairs_rev (phiT d) (phiT_symm d) (fun i => rho5 (b i))
          (fpath (zB (j - 1 - 1)) zT (t - 1) (rho5 τd)) t (fun i hi => hTrev i hi rfl),
          framedLBs_eq_flb _ _ _ (by omega), show t - 1 + 1 = t by omega, Multiset.coe_reverse]
        rfl
    refine goodList_of_base (t0 := 0) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 21) hℓ ?_
      (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
    have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by
      simp
    rw [e2, hsplit, ← Multiset.coe_add, hTlist, hBlist]
    rw [show (n / 6 : ℚ) * 0 + I.e + 21 = I.e + 21 by ring,
      add_comm ((framedLBs (phiB d) (rho5 ustar) zB (j - 1 - 1) (zB (j - 1 - 1)) : List ℚ) :
        Multiset ℚ)] at key
    exact key


variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The UU0 strip strategy** (`t = 0`, `j = m + 1 ≤ k`). -/
theorem strip_UU0W (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) {bwin : ℚ × ℚ}
    (hb1 : bwin.1 = kl - 4 * I.u1 - kh) (hb2 : bwin.2 = kl - 4 * I.u1)
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m + 1 ≤ kA A)
    {y : ℚ} (hy0 : 0 ≤ y) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl))
    (hslack : 0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩
      (mdl.QU kl) y false bwin none d 0 true) I.u1 I.e) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hmk; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨u', hu'A, hu'U, hne', hcop, hyu⟩ :=
    partner_UUW H.hC H.hN1 H.hV H.hn huA.1 hA hrs H.hkl hsur
  have hu'mem : u' ∈ A.filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := (A.filter IsU) \ {ustar, u'} with hBWdef
  have hBWc : BW.card = kA A - 2 := card_UA_erase2 hne hu'mem hne'
  have hBW : m - 1 ≤ BW.card := by omega
  set S := uu0Strat (A := A) (m := m) hne u' (by omega) hu'A hu'U hne' hcop hBW with hS
  refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
  have hSt : S.t = 0 := rfl
  have hSu : S.u' = u' := rfl
  have hwS : S.w = uu0W BW ustar (m - 1) := rfl
  have hBW' : m - 1 ≤ BW.card := hBW
  set b := bUU 0 u' S.τ S.w with hb
  have hdem : ∀ dd, S.demands dd = demand A b 0 (block 0 S.τ) dd := by
    intro dd
    show demandUU A S.t S.u' S.τ S.w dd = _
    rw [hSt, hSu, hb]; rfl
  have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
  have hbi : ∀ i, 1 ≤ i → b i = S.w (i - 1) := by
    intro i hi; rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]; rfl
  have hwmem : ∀ i, i < m → S.w i ∈ A ∧ IsU (S.w i) := by
    intro i hi
    rw [hwS]; unfold uu0W
    split_ifs with h
    · have := wget_mem hBW' (ilIdx_lt h)
      exact mem_filter.1 (mem_sdiff.1 this).1
    · exact huA
  have hcls : ∀ i ≤ m, b i ∈ A ∧ IsU (b i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hb0]; exact ⟨hu'A, hu'U⟩
    · rw [hbi i hpos]; exact hwmem _ (by omega)
  set Λ : ℕ → ℚ := fun dd => if dd < 0 then phiT d (rho5 (b dd)) (rho5 (b (dd + 1)))
      else phiB d (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
  have hℓ : ∀ dd < m, (n / 6 : ℚ) * Λ dd - I.e ≤ (S.demands dd).card := by
    intro dd hdd
    have h1 := hcls dd (by omega)
    have h2 := hcls (dd + 1) (by omega)
    rw [hdem]
    exact demand_phi H.hC H.hn hA H.hd2 hq H.hD H.hrh b 0 (block 0 S.τ) dd ⟨h1.1, h2.1⟩
      ⟨Or.inr h1.2, Or.inr h2.2⟩ (fun _ => ⟨h1.2, h2.2⟩)
  set zB := zwin BW (m - 1) with hzB
  have hpath : ∀ i ≤ m, rho5 (b i) = fpath (rho5 u') zB (m - 1) (rho5 ustar) i := by
    intro i hi
    unfold fpath
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hb0, if_pos rfl]
    · rw [hbi i hpos, hwS, if_neg (by omega)]
      unfold uu0W
      by_cases him : i ≤ m - 1
      · rw [if_pos (by omega), if_pos him, hzB, zwin_eq_wget]
      · rw [if_neg (by omega), if_neg him]
  have hlist : (List.range m).map Λ = framedLBs (phiB d) (rho5 u') zB (m - 1) (rho5 ustar) := by
    have e1 : (List.range m).map Λ =
        (List.range m).map (fun i => phiB d (rho5 (b i)) (rho5 (b (i + 1)))) := by
      apply List.map_congr_left
      intro i _
      simp only [hΛ]; simp
    rw [e1, map_pairs_fwd (phiB d) (fun i => rho5 (b i))
      (fpath (rho5 u') zB (m - 1) (rho5 ustar)) m hpath,
      framedLBs_eq_flb _ _ _ (by omega), show m - 1 + 1 = m by omega]
    rfl
  -- the model
  have hbwin : bwin.1 < bwin.2 := by rw [hb1, hb2]; linarith [H.hkh0]
  have hQU := H.hV.1
  have hmod := bw_UU0_eq mdl I.u1 I.THR Mb Mt (mdl.QU kl) y bwin d hbwin H.hMb hQU (hQU kl) hy0
  rw [hmod] at hslack
  have hLB : bwin.2 - bwin.1 = kh := by rw [hb1, hb2]; ring
  have hMbpos : (0 : ℚ) < Mb := by exact_mod_cast (show 0 < Mb by have := H.hMb; omega)
  have hwB : 1 ≤ (bwin.2 - bwin.1) / Mb * (n / 6) := by rw [hLB]; exact H.hw H.hMb H.hMbw
  have hLBe : (Mb : ℚ) * ((bwin.2 - bwin.1) / Mb) = bwin.2 - bwin.1 := by field_simp
  have hxB0 := H.bridge_H1 hb1 hb2 (F := {ustar, u'}) card_le_two (K := m - 1) hBW
  have hNB : ((m - 1 : ℕ) : ℚ) ≤ (bwin.2 - bwin.1) * (n / 6) + 1 := by
    rw [hLB]
    have h1 : ((m - 1 : ℕ) : ℚ) ≤ kA A := by exact_mod_cast (show m - 1 ≤ kA A by omega)
    have := H.hkh
    linarith
  have key := core_F (phiB_mono d) (phiB_symm d) (monoShift H.hV.2.1 bwin.1) hq hwB H.hMb hLBe
    (NB := m - 1) (by omega) hNB zB hxB0 hyu hrs (D := (bwin.2 - bwin.1) / Mb + 0 / Mt)
    (by simp) hqu he0 hslack
  refine goodList_of_base (t0 := 0) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 21) hℓ ?_
    (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
  have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by simp
  rw [e2, hlist]
  rwa [show (n / 6 : ℚ) * 0 + I.e + 21 = I.e + 21 by ring] at key


variable {I : Iv} {mdl : Model} {n : ℕ} {A : Finset ℕ} {kl kh rl rh d : ℚ} {Mb Mt : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The UU strip strategy** (`t ≥ 1`). -/
theorem strip_UUW (H : SCtxW I mdl n A kl kh rl rh d Mb Mt) {bwin twin : ℚ × ℚ}
    (hb1 : bwin.1 = kl - 4 * I.u1 - kh) (hb2 : bwin.2 = kl - 4 * I.u1)
    (ht1 : twin.1 = rl - rh - 4 * I.u1) (ht2 : twin.2 = 1 - rh - 4 * I.u1)
    {m t : ℕ} (htpos : 1 ≤ t) (htm : t ≤ m) (hjk : m + 1 - t ≤ kA A) (hj4 : 4 ≤ m + 1 - t)
    (htT : t ≤ (A.filter IsT).card)
    {y : ℚ} (hy0 : 0 ≤ y) (hsur : I.THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl)) (o : Bool)
    (hslack : 0 ≤ slackPv K0 (buildWindows ⟨mdl, I.u1, Mb, I.THR⟩ ⟨mdl, I.u1, Mt, I.THR⟩
      (mdl.QU kl) y o bwin (some twin) d 0 false) I.u1 I.e) : Supplies A m := by
  classical
  have hA := H.hA
  have hq := H.hq
  have hqu := H.hqu
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  set j := m + 1 - t with hjdef
  set jj := j - 1 with hjjdef
  have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hjk; omega)
  set ustar := topEl (A.filter IsU) hne with hustar
  have huA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hrs : mdl.QU kl ≤ rho5 ustar := topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
  obtain ⟨u', hu'A, hu'U, hne', hcop, hyu⟩ :=
    partner_UUW H.hC H.hN1 H.hV H.hn huA.1 hA hrs H.hkl hsur
  have hu'mem : u' ∈ A.filter IsU := mem_filter.2 ⟨hu'A, hu'U⟩
  set BW := (A.filter IsU) \ {ustar, u'} with hBWdef
  set TB := A.filter IsT with hTBdef
  have hBWc : BW.card = kA A - 2 := card_UA_erase2 hne hu'mem hne'
  have hBW : j - 2 ≤ BW.card := by omega
  set S := uuStrat (A := A) (m := m) hne u' t j o (by omega) (by omega) hu'A hu'U hne' hcop hBW htT
    with hS
  have hwS : S.w = tuW BW ustar jj := rfl
  have hτS : S.τ = uuTau TB t o := rfl
  refine Or.inr ⟨S, fun dd => (S.demands dd).card, fun _ _ => le_rfl, ?_⟩
  set b := bUU t u' S.τ S.w with hb
  have huuE : uuE t = t + 1 := by unfold uuE; rw [if_neg (by omega)]
  have hb0 : b 0 = u' := by rw [hb]; unfold bUU; rw [if_pos rfl]
  have hbτ : ∀ i, 1 ≤ i → i ≤ t → b i = S.τ (i - 1) := fun i h1 h2 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_pos h2]
  have hbw : ∀ i, t + 1 ≤ i → b i = S.w (i - 1 - t) := fun i h1 => by
    rw [hb]; unfold bUU; rw [if_neg (by omega), if_neg (by omega)]
  have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (t + 1 ≤ i → IsU (b i)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hb0]; exact ⟨hu'A, Or.inr hu'U, fun _ => hu'U⟩
    by_cases hit : i ≤ t
    · rw [hbτ i hpos hit]
      exact ⟨S.hτA _ (by show i - 1 < t; omega), Or.inl (S.hτT _ (by show i - 1 < t; omega)),
        fun h => absurd h (by omega)⟩
    · rw [hbw i (by omega)]
      exact ⟨S.hwA _ (by show i - 1 - t < j - 1; omega),
        Or.inr (S.hwU _ (by show i - 1 - t < j - 1; omega)),
        fun _ => S.hwU _ (by show i - 1 - t < j - 1; omega)⟩
  set Λ : ℕ → ℚ := fun dd => if dd < t + 1 then phiT d (rho5 (b dd)) (rho5 (b (dd + 1)))
    else phiB d (rho5 (b dd)) (rho5 (b (dd + 1))) with hΛ
  have hℓ : ∀ dd < m, (n / 6 : ℚ) * Λ dd - I.e ≤ (S.demands dd).card := by
    intro dd hdd
    have h1 := hcls dd (by omega)
    have h2 := hcls (dd + 1) (by omega)
    show _ ≤ ((demand A b (uuE t) (block t S.τ) dd).card : ℚ)
    rw [huuE]
    exact demand_phi H.hC H.hn hA H.hd2 hq H.hD H.hrh b (t + 1) (block t S.τ) dd ⟨h1.1, h2.1⟩
      ⟨h1.2.1, h2.2.1⟩ (fun h => ⟨h1.2.2 h, h2.2.2 (by omega)⟩)
  -- the windows and the sockets
  set zB := zwin BW (jj - 1) with hzB
  set zT := zwin TB t with hzT
  have hw0 : rho5 (b (t + 1)) = zB (jj - 1 - 1) := by
    rw [hbw (t + 1) le_rfl, show t + 1 - 1 - t = 0 by omega, hwS, tu_w_zero (by omega), hzB,
      zwin_eq_wget]
    congr 2
  have hbB : ∀ i ≤ jj - 1, rho5 (b (t + 1 + i)) =
      fpath (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) (jj - 1 - i) := by
    intro i hi
    rw [hbw (t + 1 + i) (by omega), show t + 1 + i - 1 - t = i by omega, hwS]
    unfold fpath
    by_cases hi1 : i = jj - 1
    · rw [if_pos (by omega), hi1, tu_w_last (by omega)]
    · rw [if_neg (by omega)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by omega), tu_w_zero (by omega), hzB, zwin_eq_wget]
        congr 2
      · rw [if_pos (by omega), tu_w_mid (by omega) (by omega), hzB, zwin_eq_wget]
        congr 3
        omega
  have hTfwd : ∀ i ≤ t + 1, o = false → rho5 (b i) =
      fpath (rho5 u') zT t (zB (jj - 1 - 1)) i := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t + 1
    · subst hit; rw [hw0, if_neg (by omega), if_neg (by omega)]
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_pos rfl]
      · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
        unfold uuTau
        rw [zwin_eq_wget, ho]
        unfold ori; simp
  have hTrev : ∀ i ≤ t + 1, o = true → rho5 (b i) =
      fpath (zB (jj - 1 - 1)) zT t (rho5 u') (t + 1 - i) := by
    intro i hi ho
    unfold fpath
    by_cases hit : i = t + 1
    · subst hit; rw [hw0, Nat.sub_self, if_pos rfl]
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hb0, if_neg (by omega), if_neg (by omega)]
      · rw [hbτ i hpos (by omega), hτS, if_neg (by omega), if_pos (by omega), hzT]
        unfold uuTau
        rw [zwin_eq_wget, ho]
        unfold ori
        simp only [if_true]
        congr 3
        omega
  -- the bridge list
  have hBlist : ((List.range (jj - 1)).map (fun i => Λ (t + 1 + i)) : Multiset ℚ) =
      ((framedLBs (phiB d) (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) : List ℚ) :
        Multiset ℚ) := by
    have e1 : (List.range (jj - 1)).map (fun i => Λ (t + 1 + i)) =
        (List.range (jj - 1)).map
          (fun i => phiB d (rho5 (b (t + 1 + i))) (rho5 (b (t + 1 + (i + 1))))) := by
      apply List.map_congr_left
      intro i hi
      simp only [hΛ]
      rw [if_neg (by omega)]
      rfl
    rw [e1, map_pairs_rev (phiB d) (phiB_symm d) (fun i => rho5 (b (t + 1 + i)))
      (fpath (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1))) (jj - 1) hbB,
      framedLBs_eq_flb _ _ _ (by omega), show jj - 1 - 1 + 1 = jj - 1 by omega,
      Multiset.coe_reverse]
    rfl
  have hTlist : ((List.range (t + 1)).map Λ : Multiset ℚ) =
      ((realT (phiT d) (rho5 u') zT t (zB (jj - 1 - 1)) o : List ℚ) : Multiset ℚ) := by
    have e1 : (List.range (t + 1)).map Λ =
        (List.range (t + 1)).map (fun i => phiT d (rho5 (b i)) (rho5 (b (i + 1)))) := by
      apply List.map_congr_left
      intro i hi
      simp only [hΛ]
      rw [if_pos (List.mem_range.1 hi)]
    rw [e1]
    unfold realT
    cases o
    · simp only [Bool.false_eq_true, if_false]
      rw [map_pairs_fwd (phiT d) (fun i => rho5 (b i))
        (fpath (rho5 u') zT t (zB (jj - 1 - 1))) (t + 1) (fun i hi => hTfwd i hi rfl),
        framedLBs_eq_flb _ _ _ htpos]
      rfl
    · simp only [if_true]
      rw [map_pairs_rev (phiT d) (phiT_symm d) (fun i => rho5 (b i))
        (fpath (zB (jj - 1 - 1)) zT t (rho5 u')) (t + 1) (fun i hi => hTrev i hi rfl),
        framedLBs_eq_flb _ _ _ htpos, Multiset.coe_reverse]
      rfl
  have hsplit : (List.range m).map Λ =
      (List.range (t + 1)).map Λ ++ (List.range (jj - 1)).map (fun i => Λ (t + 1 + i)) := by
    rw [← map_range_add]; congr 2; omega
  -- the model
  have hbwin : bwin.1 < bwin.2 := by rw [hb1, hb2]; linarith [H.hkh0]
  have htwin : twin.1 < twin.2 := by rw [ht1, ht2]; linarith [H.hrl1]
  have hQU := H.hV.1
  have hQT := H.hV.2.2.1
  have hmod := bw_TU_eq mdl I.u1 I.THR Mb Mt (mdl.QU kl) y o bwin twin d hbwin htwin H.hMb H.hMt
    hQU hQT (hQU kl) hy0
  rw [hmod] at hslack
  have hLB : bwin.2 - bwin.1 = kh := by rw [hb1, hb2]; ring
  have hLT : twin.2 - twin.1 = 1 - rl := by rw [ht1, ht2]; ring
  have hMbpos : (0 : ℚ) < Mb := by exact_mod_cast (show 0 < Mb by have := H.hMb; omega)
  have hMtpos : (0 : ℚ) < Mt := by exact_mod_cast (show 0 < Mt by have := H.hMt; omega)
  have hwB : 1 ≤ (bwin.2 - bwin.1) / Mb * (n / 6) := by rw [hLB]; exact H.hw H.hMb H.hMbw
  have hwT : 1 ≤ (twin.2 - twin.1) / Mt * (n / 6) := by rw [hLT]; exact H.hw H.hMt H.hMtw
  have hLBe : (Mb : ℚ) * ((bwin.2 - bwin.1) / Mb) = bwin.2 - bwin.1 := by field_simp
  have hLTe : (Mt : ℚ) * ((twin.2 - twin.1) / Mt) = twin.2 - twin.1 := by field_simp
  have hD : 2 * ((bwin.2 - bwin.1) / Mb) + (twin.2 - twin.1) / Mt ≤
      2 * (bwin.2 - bwin.1) / Mb + (twin.2 - twin.1) / Mt := le_of_eq (by ring)
  have hxB := H.bridge_H1 hb1 hb2 (F := {ustar, u'}) card_le_two (K := jj - 1)
    (by rw [← hBWdef]; omega)
  rw [← hBWdef] at hxB
  have hNB : ((jj - 1 : ℕ) : ℚ) ≤ (bwin.2 - bwin.1) * (n / 6) := by
    rw [hLB]
    have h1 : ((jj - 1 : ℕ) : ℚ) + 1 ≤ kA A := by exact_mod_cast (show jj - 1 + 1 ≤ kA A by omega)
    have := H.hkh
    linarith
  have hbend : cellVal (fun s => mdl.QU (bwin.1 + s)) ((bwin.2 - bwin.1) / Mb) (Mb - 1) ≤
      zB (jj - 1 - 1) := by
    refine le_trans ?_ (hxB (jj - 1 - 1) (by omega))
    unfold cellVal
    apply H.hV.2.1
    have c1 : ((jj - 1 - 1 : ℕ) : ℚ) = ((jj - 1 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [c1]
    simp only [sub_self, zero_div, sub_zero]
    have c2 : ((Mb - 1 : ℕ) : ℚ) = (Mb : ℚ) - 1 := by
      rw [Nat.cast_sub (by have := H.hMb; omega)]; simp
    rw [c2]
    have hw0' : 0 ≤ (bwin.2 - bwin.1) / Mb := by rw [hLB]; exact div_nonneg H.hkh0.le hMbpos.le
    nlinarith
  have hxT0 := H.T_H1 ht1 ht2 (F := ∅) (by simp) (K := t) (by rw [sdiff_empty]; exact htT)
  rw [sdiff_empty] at hxT0
  have hNT : ((t : ℕ) : ℚ) ≤ (twin.2 - twin.1) * (n / 6) + 1 := by
    rw [hLT]
    have h1 := H.hTAle
    have h2 : (t : ℚ) ≤ (A.filter IsT).card := by exact_mod_cast htT
    linarith
  have key := core_BF (phiB_mono d) (phiB_symm d) (phiT_mono d) (phiT_symm d)
    (monoShift H.hV.2.1 bwin.1) (monoShift H.hV.2.2.2.1 twin.1)
    hq hwB hwT H.hMb H.hMt hLBe hLTe (NB := jj - 1) (NT := t) (by omega) hNB htpos hNT
    zB hxB zT hxT0 hrs hyu hbend o hD hqu he0 hslack
  refine goodList_of_base (t0 := 0) (by omega) he0 (by norm_num : (0 : ℚ) ≤ 21) hℓ ?_
    (fun dd hdd => absurd hdd (by omega)) (by norm_num) (I0 := 0) (by norm_num)
  have e2 : (List.range (m - 0)).map (fun i => Λ (0 + i)) = (List.range m).map Λ := by
    simp
  rw [e2, hsplit, ← Multiset.coe_add, hTlist, hBlist]
  rw [show (n / 6 : ℚ) * 0 + I.e + 21 = I.e + 21 by ring,
    add_comm ((framedLBs (phiB d) (rho5 ustar) zB (jj - 1 - 1) (zB (jj - 1 - 1)) : List ℚ) :
      Multiset ℚ)] at key
  exact key


set_option maxHeartbeats 2000000 in
/-- **Strip soundness on one interval** (F5's `midStripSound`, with the interval facts as
hypotheses instead of `I ∈ ivs`; `W ≤ 5`). -/
theorem stripSound_ivW {I : Iv} (hC : IvConstsOK I) (hN1 : 4801 ≤ I.N1) (hN2 : I.N2 < 37182145)
    (hnum : (1 + (I.e : ℚ)) * 120 ≤ 9 * I.N1) {mdl : Model} (hV : ModelValid I mdl)
    {ia ib ic : ℕ} (hGrid : GridBox ia ib ic) (hStrip : StripBox ia ib ic) (hP : StripPasses I mdl ia)
    {n : ℕ} (hn : InIv I n) {A : Finset ℕ} {m : ℕ} (hInst : Inst n A m) (h3k : 3 * kA A ≤ n)
    (h6r : 6 * Rr n A ≤ n) (hB : InBox n A m ia ib ic) : Supplies A m := by
  obtain ⟨hib, hic⟩ := hStrip
  have hib' := hib.symm
  subst hib' hic
  obtain ⟨hAsub, hcard, hm2, hmn⟩ := hInst
  have hDr := Dd_eq hAsub hcard
  have hnpos : 0 < n := by have := hn.1; omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  have hia1 : 1 ≤ ia := hGrid.1
  -- the sub-box
  obtain ⟨i, hi10, hi1, hi2⟩ := pick10 (10 * ia) (1200 * kA A) n
    (by nlinarith) (by nlinarith)
  obtain ⟨jj, hj10, hj1, hj2⟩ := pick10 (10 * ia) (1200 * Rr n A) n
    (by nlinarith) (by nlinarith)
  have hrk : Rr n A < kA A := by omega
  have hjji : jj ≤ i := by
    have : (10 * ia + jj) * n < (10 * ia + i + 1) * n := by
      calc (10 * ia + jj) * n ≤ 1200 * Rr n A := hj1
        _ < 1200 * kA A := by omega
        _ ≤ (10 * ia + i + 1) * n := hi2
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  set a : ℚ := (ia : ℚ) / 20 with ha
  set kl : ℚ := a + 1 / 200 * (i : ℚ) with hkl
  set kh : ℚ := kl + 1 / 200 with hkh
  set rl : ℚ := a + 1 / 200 * (jj : ℚ) with hrl
  set rh : ℚ := min (min (min (rl + 1 / 200) kh) (a + Mid.H)) 1 with hrh
  have hmem : (kl, kh, rl, rh) ∈ stripSubs ia := by
    unfold stripSubs
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨(i : ℚ), ?_, (jj : ℚ), ⟨?_, ?_⟩, rfl⟩
    · simp; exact hi10
    · simp; exact hj10
    have hH : Mid.H = 1 / 20 := rfl
    have : (jj : ℚ) ≤ i := by exact_mod_cast hjji
    have : (jj : ℚ) < 10 := by exact_mod_cast hj10
    rw [lt_min_iff, hH]
    constructor <;> linarith
  obtain ⟨Mb, Mt, hsub⟩ := hP _ hmem
  obtain ⟨⟨hMb, hMbw⟩, ⟨hMt, hMtw⟩, hopt1, hopt2⟩ := stripSubG_spec hsub
  rw [show (kl - 4 * I.u1) - (kl - 4 * I.u1 - kh) = kh by ring] at hMbw
  rw [show (1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1) = 1 - rl by ring] at hMtw
  -- rational facts
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hq : 0 < q := by rw [hqdef]; positivity
  have hH : Mid.H = 1 / 20 := rfl
  have c1 : (((10 * ia + i) * n : ℕ) : ℚ) ≤ ((1200 * kA A : ℕ) : ℚ) := by exact_mod_cast hi1
  have c2 : ((1200 * kA A : ℕ) : ℚ) ≤ (((10 * ia + i + 1) * n : ℕ) : ℚ) := by exact_mod_cast hi2
  have c3 : (((10 * ia + jj) * n : ℕ) : ℚ) ≤ ((1200 * Rr n A : ℕ) : ℚ) := by exact_mod_cast hj1
  have c4 : ((1200 * Rr n A : ℕ) : ℚ) ≤ (((10 * ia + jj + 1) * n : ℕ) : ℚ) := by exact_mod_cast hj2
  have c5 : ((ia * n : ℕ) : ℚ) ≤ ((120 * kA A : ℕ) : ℚ) := by exact_mod_cast h1
  have c6 : ((120 * kA A : ℕ) : ℚ) ≤ (((ia + 1) * n : ℕ) : ℚ) := by exact_mod_cast h2
  have c7 : ((ia * n : ℕ) : ℚ) ≤ ((120 * Rr n A : ℕ) : ℚ) := by exact_mod_cast h3
  have c8 : ((120 * Rr n A : ℕ) : ℚ) ≤ (((ia + 1) * n : ℕ) : ℚ) := by exact_mod_cast h4
  have c9 : ((19 * n : ℕ) : ℚ) < ((120 * m : ℕ) : ℚ) := by exact_mod_cast h5
  have c10 : ((6 * Rr n A : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h6r
  have c11 : ((Dd n A + Rr n A + 1 : ℕ) : ℚ) = (kA A : ℚ) := by exact_mod_cast hDr
  push_cast at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  have hkl' : kl * q ≤ (kA A : ℚ) := by rw [hkl, ha, hqdef]; nlinarith
  have hkh' : (kA A : ℚ) ≤ kh * q := by rw [hkh, hkl, ha, hqdef]; nlinarith
  have hrl' : rl * q ≤ (Rr n A : ℚ) := by rw [hrl, ha, hqdef]; nlinarith
  have hrh' : (Rr n A : ℚ) ≤ rh * q := by
    rw [hrh, min_mul_of_nonneg _ _ hq.le, min_mul_of_nonneg _ _ hq.le,
      min_mul_of_nonneg _ _ hq.le]
    refine le_min (le_min (le_min ?_ ?_) ?_) ?_
    · rw [hrl, ha, hqdef]; nlinarith
    · have : (Rr n A : ℚ) + 1 ≤ kA A := by linarith [show (0 : ℚ) ≤ Dd n A from Nat.cast_nonneg _]
      linarith
    · rw [ha, hH, hqdef]; nlinarith
    · rw [hqdef]; linarith
  have hD' : (Dd n A : ℚ) ≤ min (kh - rl) Mid.H * q := by
    rw [min_mul_of_nonneg _ _ hq.le]
    refine le_min ?_ ?_
    · nlinarith
    · rw [hH, hqdef]; nlinarith
  have hd0 : 0 ≤ min (kh - rl) Mid.H := by
    have : (jj : ℚ) ≤ i := by exact_mod_cast hjji
    rw [hH]; refine le_min ?_ (by norm_num)
    rw [hkh, hkl, hrl]; nlinarith
  have hd2 : min (kh - rl) Mid.H ≤ 2 := (min_le_right _ _).trans (by rw [hH]; norm_num)
  have hTA : (1 - rh) * q - 1 / 3 ≤ ((tts n ∩ A).card : ℚ) := by
    have h := card_TA n A
    have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
    push_cast at this
    have := card_T_ge n
    rw [hqdef] at hrh' ⊢
    nlinarith
  have H : SCtxW I mdl n A kl kh rl rh (min (kh - rl) Mid.H) Mb Mt :=
    { hC := hC, hN1 := by omega, hN2 := hN2, hV := hV, hn := hn, hA := hAsub,
      hkl := hkl', hkh := hkh', hrl := hrl', hrh := hrh', hD := hD', hd0 := hd0, hd2 := hd2,
      hTA := hTA, hMb := hMb, hMbw := hMbw, hMt := hMt, hMtw := hMtw }
  have hq1 : I.q1 ≤ q := H.hqq1
  have hI0 : 1 + (I.e : ℚ) ≤ (n / 6) * (1 / 2 - min (kh - rl) Mid.H) := by
    have hd' : min (kh - rl) Mid.H ≤ 1 / 20 := (min_le_right _ _).trans (by rw [hH])
    have : I.q1 * (9 / 20) ≤ q * (1 / 2 - min (kh - rl) Mid.H) := by
      have := mul_le_mul hq1 (show (9 / 20 : ℚ) ≤ 1 / 2 - min (kh - rl) Mid.H by linarith)
        (by norm_num) hq.le
      linarith
    unfold Iv.q1 at this
    rw [← hqdef]
    nlinarith
  -- sizes
  have hk4 : 4 ≤ kA A := by
    have : (4 : ℚ) < kA A := by
      have hN1q : (4801 : ℚ) ≤ n := by exact_mod_cast (show 4801 ≤ n by have := hn.1; omega)
      have : (1 : ℚ) ≤ ia := by exact_mod_cast hia1
      nlinarith
    exact_mod_cast this.le
  have hm3 : 3 ≤ m := by
    have hN1q : (4801 : ℚ) ≤ n := by exact_mod_cast (show 4801 ≤ n by have := hn.1; omega)
    have : (3 : ℚ) < m := by nlinarith
    exact_mod_cast this.le
  -- `|T_A| ≥ m + 1 - k`
  have hTm : m + 1 - kA A ≤ (A.filter IsT).card := by
    rw [filterT_eq hAsub]
    have hsl := slack_identity (m := m) hAsub hcard
    have hTge := card_T_ge n
    have hmq : (m : ℚ) ≤ q := by
      have : ((n / 6 : ℕ) : ℚ) ≤ (n : ℚ) / 6 := Nat.cast_div_le
      have h' : (m : ℚ) ≤ ((n / 6 : ℕ) : ℚ) := by exact_mod_cast hmn
      linarith
    have hTm' : m ≤ (tts n).card := by
      have : (m : ℚ) < (tts n).card + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    omega
  by_cases hkm : kA A ≤ m
  · -- `t = m + 1 - k ≥ 1`, `j = k`
    rcases hopt1 with ⟨x, o, hx0, hsurx, hsl⟩ | ⟨y, o, hy0, hsury, hsl⟩
    · exact strip_TUW H rfl rfl rfl rfl (m := m) (t := m + 1 - kA A) (by omega) (by omega)
        (by omega) (by omega) hTm hx0 hsurx o hsl hI0
    · exact strip_UUW H rfl rfl rfl rfl (m := m) (t := m + 1 - kA A) (by omega) (by omega)
        (by omega) (by omega) hTm hy0 hsury o hsl
  · -- `t = 0`: `κ_h > 19/20`
    have hkh19 : 19 / 20 ≤ kh := by
      have : (m : ℚ) + 1 ≤ kA A := by exact_mod_cast (show m + 1 ≤ kA A by omega)
      have h19 : 19 / 20 * q < kh * q := by rw [hqdef]; nlinarith
      exact (lt_of_mul_lt_mul_right h19 hq.le).le
    rcases hopt2 hkh19 with ⟨x, o, hx0, hsurx, hsl⟩ | ⟨y, hy0, hsury, hsl⟩
    · -- the fallback `(j, t) = (m, 1)`
      have hne : (A.filter IsU).Nonempty := card_pos.1 (by unfold kA at hk4; omega)
      have huA := mem_filter.1 (topEl_mem _ hne)
      have hrs : mdl.QU kl ≤ rho5 (topEl (A.filter IsU) hne) :=
        topEl_value H.hUsub hne (qvalid_U H.hV H.hn) H.hkl
      obtain ⟨τ, hτA, hτT, -, -⟩ :=
        partner_TUW H.hC H.hN1 H.hV H.hn huA.1 hAsub huA.2 hrs H.hrh hsurx
      have hT1 : 1 ≤ (A.filter IsT).card := card_pos.2 ⟨τ, mem_filter.2 ⟨hτA, hτT⟩⟩
      exact strip_TUW H rfl rfl rfl rfl (m := m) (t := 1) le_rfl (by omega) (by omega) (by omega)
        hT1 hx0 hsurx o hsl hI0
    · exact strip_UU0W H rfl rfl (m := m) hm2 (by omega) hy0 hsury hsl


end Erdos883.AsymSound
