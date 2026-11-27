import Erdos883.MidSoundS7

/-!
# Mid-range soundness (F5), part S8: **`MidStripSound` is proved**

Sub-box choice (`pick10`), the instance context (`SCtx`), and the case split on the real
`t = m + 1 - min(k, m + 1)`:
* `t ≥ 1` (`k ≤ m`): the certified TU (`strip_TU`) or UU (`strip_UU`) option, `j = k`;
* `t = 0` (`k ≥ m + 1`, hence `κ_h > 19/20`): the certified TU fallback `(j, t) = (m, 1)`
  (`strip_TU`) or UU0 (`strip_UU0`).
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

lemma ivs_strip : ∀ I ∈ ivs, 4801 ≤ I.N1 ∧ I.N2 < 37182145 ∧ I.W = 4 ∧
    (1 + (I.e : ℚ)) * 120 ≤ 9 * I.N1 := by
  intro I hI
  simp only [ivs, List.mem_cons, List.mem_nil_iff, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The `1/10`-subdivision containing `b`. -/
lemma pick10 (base b n : ℕ) (h1 : base * n ≤ b) (h2 : b ≤ (base + 10) * n) :
    ∃ i, i < 10 ∧ (base + i) * n ≤ b ∧ b ≤ (base + i + 1) * n := by
  classical
  have hex : ∃ i, b ≤ (base + i + 1) * n := ⟨9, by simpa [add_assoc] using h2⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (show b ≤ (base + 9 + 1) * n by simpa [add_assoc] using h2)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, add_zero]; exact h1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show base + (Nat.find hex - 1) + 1 = base + Nat.find hex by omega] at this
      omega

set_option maxHeartbeats 2000000 in
/-- **`MidStripSound` is proved.** -/
theorem midStripSound : MidStripSound := by
  intro I hI hC mdl hV ia ib ic hGrid hStrip hP n hn A m hInst h3k h6r hB
  obtain ⟨hib, hic⟩ := hStrip
  have hib' := hib.symm
  subst hib' hic
  obtain ⟨hN1, hN2, hW, hnum⟩ := ivs_strip I hI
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
  have H : SCtx I mdl n A kl kh rl rh (min (kh - rl) Mid.H) Mb Mt :=
    { hC := hC, hW5 := by omega, hN1 := by omega, hN2 := hN2, hV := hV, hn := hn, hA := hAsub,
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
    · exact strip_TU H rfl rfl rfl rfl (m := m) (t := m + 1 - kA A) (by omega) (by omega)
        (by omega) (by omega) hTm hx0 hsurx o hsl hI0
    · exact strip_UU H rfl rfl rfl rfl (m := m) (t := m + 1 - kA A) (by omega) (by omega)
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
        partner_TU H.hC H.hW5 H.hN1 H.hV H.hn huA.1 hAsub huA.2 hrs H.hrh hsurx
      have hT1 : 1 ≤ (A.filter IsT).card := card_pos.2 ⟨τ, mem_filter.2 ⟨hτA, hτT⟩⟩
      exact strip_TU H rfl rfl rfl rfl (m := m) (t := 1) le_rfl (by omega) (by omega) (by omega)
        hT1 hx0 hsurx o hsl hI0
    · exact strip_UU0 H rfl rfl (m := m) hm2 (by omega) hy0 hsury hsl

end Erdos883.MidSound
