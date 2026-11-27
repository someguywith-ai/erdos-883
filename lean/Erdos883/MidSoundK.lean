import Erdos883.MidSoundTOnly
import Erdos883.LinkStrat
import Erdos883.LinkMid

/-!
# Mid-range soundness (F4), part 2: the small-`κ` regime — `MidSmallKSound`

M1's Proposition "small-κ certificate" (`agents/m1/m1_lower_n0.tex`): S1's TU strategy
(`t = min(m, |T_A|)`, `j = m + 1 - t`, bridges = any `j` units incl. `u*`, block = `τ_def` plus
the top `t - 1` of `T_A ∖ {τ_def}` interleaved), the bulk Cell Lemma on the `T`-window
(`tonly_dgood`), and the Shift Lemma with the `≤ r + 2` inserted demands (`goodList_of_split`).
-/

namespace Erdos883.MidSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box

lemma ivs_facts : ∀ I ∈ ivs, 4801 ≤ I.N1 ∧ I.N1 ≤ I.N2 ∧ I.W = 4 := by
  intro I hI
  simp only [ivs, List.mem_cons, List.mem_nil_iff, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every unit / `T`-element of `A` has `ρ ≥ v_min = min(Q_U(0), Q_T(0))`. -/
lemma vmin_le {I : Iv} {mdl : Model} (hV : ModelValid I mdl) {n : ℕ} (hn : InIv I n)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) {x : ℕ} (hx : x ∈ A) (hc : IsT x ∨ IsU x) :
    min (mdl.QU 0) (mdl.QT 0) ≤ rho5 x := by
  rcases hc with hT | hU
  · have hmem : x ∈ tts n := by rw [mem_tts]; exact ⟨hA hx, hT⟩
    exact (min_le_right _ _).trans (qvalid_T hV hn x hmem 0 (by simp))
  · have hmem : x ∈ uns n := by rw [mem_uns]; exact ⟨hA hx, hU⟩
    exact (min_le_left _ _).trans (qvalid_U hV hn x hmem 0 (by simp))

set_option maxHeartbeats 1000000 in
/-- **Small-κ, the real argument for one instance** given the three certified inequalities
(i)–(iii) of a sub-box `ρ_T ∈ [rl, rh]` with `M` cells. -/
theorem smallk_core {I : Iv} (hC : IvConstsOK I) (hN1 : 4801 ≤ I.N1) (hW : I.W = 4)
    {mdl : Model} (hV : ModelValid I mdl)
    {n : ℕ} (hn : InIv I n) {A : Finset ℕ} {m : ℕ} (hI : Inst n A m) (hk : 120 * kA A < n)
    {rl rh : ℚ} (hrl0 : 0 ≤ rl) (hrlr : rl * (n / 6) ≤ Rr n A) (hrrh : (Rr n A : ℚ) ≤ rh * (n / 6))
    {M : ℕ} (hM2 : 2 ≤ M) (hMw : (M : ℚ) + 2 ≤ (1 - rl) * I.q1)
    (h1 : rh + 2 * I.u1 ≤
      slackPv K0 (buildTOnly ⟨mdl, I.u1, M, I.THR⟩ (rl - rh - 4 * I.u1, 1 - rh - 4 * I.u1) (Mid.H - rl))
        I.u1 I.e)
    (h2 : 0 ≤ 2 * min (mdl.QU 0) (mdl.QT 0) * min (mdl.QU 0) (mdl.QT 0) - (Mid.H - rl)
      - I.e * I.u1 - (rh + 2 * I.u1))
    (h3 : 0 ≤ I.q1 * min (mdl.QU 0) (mdl.QT 0) - (2 : ℚ) ^ (I.W - 1) - 1 / 3 - rh * I.q2 - 1) :
    Supplies A m := by
  classical
  obtain ⟨hA, hcard, hm2, hmn⟩ := hI
  set vmin := min (mdl.QU 0) (mdl.QT 0) with hvmin
  set q : ℚ := (n : ℚ) / 6 with hqdef
  set r := Rr n A with hrdef
  set k := kA A with hkdef
  set dd : ℚ := Mid.H - rl with hdd
  have hN1pos : (0 : ℚ) < I.N1 := by exact_mod_cast (show 0 < I.N1 by omega)
  have hnN1 : (I.N1 : ℚ) ≤ n := by exact_mod_cast hn.1
  have hnN2 : (n : ℚ) ≤ I.N2 := by exact_mod_cast hn.2
  have hq : 0 < q := by rw [hqdef]; linarith
  have hqq1 : I.q1 ≤ q := by unfold Iv.q1; rw [hqdef]; linarith
  have hqq2 : q ≤ I.q2 := by unfold Iv.q2; rw [hqdef]; linarith
  have hqu : 1 ≤ q * I.u1 := by
    unfold Iv.u1; rw [hqdef, show (n : ℚ) / 6 * (6 / I.N1) = n / I.N1 by field_simp]
    rw [le_div_iff₀ hN1pos]; linarith
  have hu0 : 0 ≤ I.u1 := by unfold Iv.u1; positivity
  have he0 : (0 : ℚ) ≤ I.e := Nat.cast_nonneg _
  have hDr := Dd_eq hA hcard
  have hvmin0 : 0 ≤ vmin := le_min (hV.1 0) (hV.2.2.1 0)
  have hk1 : 1 ≤ k := by omega
  have hne : (A.filter IsU).Nonempty := by rw [← card_pos]; exact hk1
  set ustar := topEl (A.filter IsU) hne with hustar
  have hustarA : ustar ∈ A ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  have hH : Mid.H = 1 / 20 := rfl
  have hrh0 : 0 ≤ rh := by
    have : 0 ≤ rh * q := le_trans (by positivity) hrrh
    exact nonneg_of_mul_nonneg_left this hq
  have hkq : (k : ℚ) * 120 < n := by exact_mod_cast (show k * 120 < n by omega)
  have hDq : (Dd n A : ℚ) + 1 + rl * q ≤ k := by
    have : ((Dd n A + r + 1 : ℕ) : ℚ) = k := by exact_mod_cast hDr
    push_cast at this; linarith
  have hD : (Dd n A : ℚ) ≤ dd * q := by
    rw [hdd, hH]; linarith
  -- the defect partner `τ_def` (condition (iii) and the pool lemma)
  have hu0' : ustar ≠ 0 := (pos_of_mem hA hustarA.1).1
  have hω : omega5 ustar ≤ I.W := omega_of_iv hC hn hu0' (pos_of_mem hA hustarA.1).2
  have hpc := tu_partner_count (n := n) (A := A) (x := 0) hu0' (coprime6_of_U hustarA.2)
    (vmin_le hV hn hA hustarA.1 (Or.inr hustarA.2)) hω
  have hempty : ((tts n).filter fun τ => rho5 τ < 0) = ∅ :=
    filter_eq_empty_iff.2 (fun x _ => not_lt.2 (rho5_nonneg x))
  rw [hempty, card_empty, Nat.cast_zero, hW] at hpc
  rw [hW] at h3
  norm_num at h3 hpc
  have hpos : 0 < #(A.filter fun τ => IsT τ ∧ Nat.Coprime ustar τ ∧ 0 ≤ rho5 τ) := by
    have h4 : I.q1 * vmin ≤ q * vmin := mul_le_mul_of_nonneg_right hqq1 hvmin0
    have h5 : rh * q ≤ rh * I.q2 := mul_le_mul_of_nonneg_left hqq2 hrh0
    have hpc' : q * vmin ≤ (#(A.filter fun τ => IsT τ ∧ Nat.Coprime ustar τ ∧ 0 ≤ rho5 τ) : ℚ)
        + r + 8 := hpc
    have : (0 : ℚ) < #(A.filter fun τ => IsT τ ∧ Nat.Coprime ustar τ ∧ 0 ≤ rho5 τ) := by
      linarith
    exact_mod_cast this
  obtain ⟨τd, hτd⟩ := card_pos.1 hpos
  obtain ⟨hτdA, hτdT, hdef, -⟩ := mem_filter.1 hτd
  -- the split `t = min(m, |T_A|)`, `j = m + 1 - t`
  set a := (A.filter IsT).card with ha
  have hTA : a + r = (tts n).card := by rw [ha, filterT_eq hA]; exact card_TA n A
  have hTge := card_T_ge n
  have hTle := card_T_le n
  have hτdTA : τd ∈ A.filter IsT := mem_filter.2 ⟨hτdA, hτdT⟩
  have ha1 : 1 ≤ a := card_pos.2 ⟨τd, hτdTA⟩
  have hmq : (m : ℚ) ≤ q := by
    have : ((n / 6 : ℕ) : ℚ) ≤ (n : ℚ) / 6 := Nat.cast_div_le
    have h' : (m : ℚ) ≤ ((n / 6 : ℕ) : ℚ) := by exact_mod_cast hmn
    linarith
  have hmT : m ≤ (tts n).card := by
    have : (m : ℚ) < (tts n).card + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  set t := min m a with htdef
  set j := m + 1 - t with hjdef
  have ht1 : 1 ≤ t := le_min (by omega) ha1
  have hj1 : 1 ≤ j := by omega
  have htj : t + j = m + 1 := by omega
  have hjr : j ≤ r + 1 := by omega
  have hrk : r + 1 ≤ k := by omega
  have hBW : j - 1 ≤ ((A.filter IsU) \ {topEl (A.filter IsU) hne}).card := by
    rw [card_UA_erase]; omega
  have hTB : t - 1 ≤ ((A.filter IsT) \ {τd}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hτdTA), card_singleton]; omega
  set S := tuStrat hne τd t j false ht1 hj1 htj hτdA hτdT hdef hBW hTB with hS
  refine Or.inl ⟨S, fun d => (S.demands d).card, fun d _ => le_rfl, ?_⟩
  -- the real lower bounds `ℓ d = q (2 ρ ρ' - d) - e`
  set b := bTU S.t S.τ S.w with hb
  have hcls : ∀ i ≤ m, b i ∈ A ∧ (IsT (b i) ∨ IsU (b i)) ∧ (S.t ≤ i → IsU (b i)) := by
    intro i hi
    have := S.hm
    rw [hb]; unfold bTU
    by_cases h : i < S.t
    · rw [ite_eq_left h]
      exact ⟨S.hτA i h, Or.inl (S.hτT i h), fun h' => absurd h' (not_le.2 h)⟩
    · rw [ite_eq_right h]
      exact ⟨S.hwA _ (by omega), Or.inr (S.hwU _ (by omega)), fun _ => S.hwU _ (by omega)⟩
  have hbv : ∀ i ≤ m, vmin ≤ rho5 (b i) := fun i hi =>
    vmin_le hV hn hA (hcls i hi).1 (hcls i hi).2.1
  set ℓ : ℕ → ℚ := fun d => q * (2 * (rho5 (b d) * rho5 (b (d + 1))) - dd) - I.e with hℓdef
  have hdd2 : dd ≤ 2 := by rw [hdd, hH]; linarith
  have hℓ : ∀ d < m, ℓ d ≤ (S.demands d).card := by
    intro d hd
    have hblk : (#(block S.t S.τ) : ℚ) ≤ ((S.t : ℚ) / q) * q + 0 := by
      rw [div_mul_cancel₀ _ hq.ne', add_zero]; exact_mod_cast card_block_le _ _
    have hDE : (#(ens n \ A) : ℚ) ≤ dd * (n / 6) :=
      le_trans (by exact_mod_cast card_ens_sdiff_le n A) hD
    have hD' : (Dd n A : ℚ) ≤ (dd + 0) * (n / 6) := by rw [add_zero]; exact hD
    have h1d := hcls d (by omega)
    have h2d := hcls (d + 1) (by omega)
    have h := demand_lb_e hC hn b S.t (block S.t S.τ) hA hDE hD' hrrh hblk le_rfl d
      ⟨h1d.1, h2d.1⟩ ⟨h1d.2.1, h2d.2.1⟩ (fun h => ⟨h1d.2.2 h, h2d.2.2 (by omega)⟩)
    refine le_trans ?_ h
    have hP : 0 ≤ rho5 (b d) * rho5 (b (d + 1)) := mul_nonneg (rho5_nonneg _) (rho5_nonneg _)
    simp only [hℓdef]
    unfold realLBe connLB linkLB
    rw [← hqdef]
    have hqP : 0 ≤ q * (rho5 (b d) * rho5 (b (d + 1))) := mul_nonneg hq.le hP
    split_ifs
    · rw [min_eq_left hdd2]
    · have : 3 * (rho5 (b d) * rho5 (b (d + 1))) - dd - 0 ≤
          max 0 (3 * (rho5 (b d) * rho5 (b (d + 1))) - dd - 0) +
          max 0 (rho5 (b d) * rho5 (b (d + 1)) - rh - (S.t : ℚ) / q) :=
        le_trans (le_max_right _ _) (le_add_of_nonneg_right (le_max_left _ _))
      have := mul_le_mul_of_nonneg_left this hq.le
      linarith
  -- the base list: interior pairs of the block window (bulk Cell Lemma via `tonly_dgood`)
  set N := t - 1 with hNdef
  set TB := (A.filter IsT) \ {τd} with hTBdef
  set x : ℕ → ℚ := zwin TB N with hxdef
  have hbase_eq : ∀ d, 1 ≤ d → d + 2 ≤ t → ℓ d = q * Cell.pairLB (phiT dd) x N (d - 1) - I.e := by
    intro d hd1 hd2
    have hbd : ∀ i, 1 ≤ i → i < t → b i = wget TB N (ilIdx N (i - 1)) := by
      intro i hi1 hi2
      rw [hb]; unfold bTU
      rw [ite_eq_left (show i < S.t from hi2)]
      show tuTau TB τd t false i = _
      rw [tu_τ_pos hi1]; rfl
    simp only [hℓdef]
    rw [hbd d hd1 (by omega), hbd (d + 1) (by omega) (by omega)]
    unfold Cell.pairLB
    rw [phiT_of_nonneg (by rw [hxdef]; exact rho5_nonneg _) (by rw [hxdef]; exact rho5_nonneg _),
      show d + 1 - 1 = d - 1 + 1 by omega]
    rfl
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hrl1 : rl < 1 := by
    have : rl * q < q := by
      have : (r : ℚ) < k := by exact_mod_cast (show r < k by omega)
      linarith
    exact (mul_lt_iff_lt_one_left hq).1 this
  have hSHq : (4 : ℚ) ≤ 4 * I.u1 * q := by
    have := SH_q (show 0 < I.N1 by omega) hn.1 (n := n); unfold Iv.u1; rw [hqdef]; linarith
  have hsubT : A.filter IsT ⊆ tts n := by rw [filterT_eq hA]; exact inter_subset_left
  have hKN : N ≤ (TB).card := by
    rw [hTBdef, card_sdiff_of_subset (singleton_subset_iff.2 hτdTA), card_singleton]; omega
  have hpos : ((rl - rh - 4 * I.u1) + ((1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1))) * q ≤
      ((A.filter IsT).card : ℚ) - ({τd} : Finset ℕ).card := by
    rw [card_singleton]
    have : ((a + r : ℕ) : ℚ) = (tts n).card := by exact_mod_cast hTA
    push_cast at this
    have e1 : ((rl - rh - 4 * I.u1) + ((1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1))) * q =
      q - rh * q - 4 * I.u1 * q := by ring
    rw [e1]
    have hTge' : q - 1 / 3 ≤ ((tts n).card : ℚ) := hTge
    rw [← ha]; push_cast
    linarith
  have hH1 := zwin_H1 hsubT hKN (qvalid_T hV hn) hq hpos
  have hgood := tonly_dgood ⟨mdl, I.u1, M, I.THR⟩ hM2 hV.2.2.2.1 hV.2.2.1
    (lo := rl - rh - 4 * I.u1) (hi := 1 - rh - 4 * I.u1) (dE := dd) (uw := I.u1) (e := I.e)
    (need := rh + 2 * I.u1) (q := q) (by linarith) hq hqu he0
    (by
      show 1 ≤ ((1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1)) / M * q
      rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]
      have : (1 - rl) * I.q1 ≤ (1 - rl) * q := mul_le_mul_of_nonneg_left hqq1 (by linarith)
      have e1 : ((1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1)) * q = (1 - rl) * q := by ring
      rw [one_mul, e1]
      linarith)
    h1 (N := N)
    (by
      have : ((a + r : ℕ) : ℚ) = (tts n).card := by exact_mod_cast hTA
      push_cast at this
      have hNa : (N : ℚ) + 1 ≤ a := by exact_mod_cast (show N + 1 ≤ a by omega)
      have e1 : ((1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1)) * q = q - rl * q := by ring
      rw [e1]
      have hTle' : ((tts n).card : ℚ) ≤ q + 1 / 2 := hTle
      linarith)
    x
    (by
      intro r' hr'
      have h := hH1 r' hr'
      have e : ((N - 1 - r' : ℕ) : ℚ) = (N : ℚ) - 1 - r' := by
        have : N - 1 - r' + r' + 1 = N := by omega
        have h2 : ((N - 1 - r' + r' + 1 : ℕ) : ℚ) = N := by exact_mod_cast this
        push_cast at h2; linarith
      rw [e] at h
      exact h)
  have hneed0 : 0 ≤ q * (rh + 2 * I.u1) := mul_nonneg hq.le (by linarith)
  have hgood' := hgood.map_sub (σ := (I.e : ℚ)) (by linarith)
  rw [Multiset.map_map, Multiset.map_coe, List.map_map,
    show q * (rh + 2 * I.u1) + I.e + 21 - I.e = q * (rh + 2 * I.u1) + 21 by ring] at hgood'
  refine goodList_of_split (P := fun d => 1 ≤ d ∧ d + 2 ≤ t) (Δ := q * (rh + 2 * I.u1) + 21)
    (I0 := q * (2 * vmin * vmin - dd) - I.e) (S := r + 2) hℓ ?_ ?_ ?_ ?_ ?_
  · -- base: the dichotomy transported along `d ↦ d - 1`
    intro v
    have hdich := dichotomy_of_dgood hgood' v
    have hle : ((range m).filter (fun d => (1 ≤ d ∧ d + 2 ≤ t) ∧ ℓ d ≤ v)).card ≤
        ((range (N - 1)).filter (fun k => ((fun l => max 0 (l - (I.e : ℚ))) ∘ (fun l => q * l))
          (Cell.pairLB (phiT dd) x N k) < (v : ℚ) + 1)).card := by
      apply card_le_card_of_injOn (fun d => d - 1)
      · intro d hd
        rw [coe_filter] at hd
        obtain ⟨-, ⟨hd1, hd2⟩, hdv⟩ := hd
        rw [coe_filter]
        refine ⟨mem_range.2 (show d - 1 < N - 1 by omega), ?_⟩
        rw [hbase_eq d hd1 hd2] at hdv
        simp only [Function.comp]
        have : (0 : ℚ) ≤ v := Nat.cast_nonneg _
        rw [max_lt_iff]; constructor <;> linarith
      · intro d hd d' hd' h
        rw [coe_filter] at hd hd'
        obtain ⟨-, ⟨hd1, -⟩, -⟩ := hd
        obtain ⟨-, ⟨hd1', -⟩, -⟩ := hd'
        have h' : d - 1 = d' - 1 := h
        omega
    rcases hdich with h0 | hlt
    · left; exact Nat.le_zero.1 (hle.trans (le_of_eq h0))
    · right
      have h3 : (((range m).filter (fun d => (1 ≤ d ∧ d + 2 ≤ t) ∧ ℓ d ≤ v)).card : ℚ) ≤
        ((range (N - 1)).filter (fun k => ((fun l => max 0 (l - (I.e : ℚ))) ∘ (fun l => q * l))
          (Cell.pairLB (phiT dd) x N k) < (v : ℚ) + 1)).card := by exact_mod_cast hle
      calc (((range m).filter (fun d => (1 ≤ d ∧ d + 2 ≤ t) ∧ ℓ d ≤ v)).card : ℚ)
            + (q * (rh + 2 * I.u1) + 21)
          ≤ ((range (N - 1)).filter (fun k => ((fun l => max 0 (l - (I.e : ℚ))) ∘ (fun l => q * l))
            (Cell.pairLB (phiT dd) x N k) < (v : ℚ) + 1)).card + (q * (rh + 2 * I.u1) + 21) := by
            linarith
        _ < v + 1 := hlt
  · -- inserted demands: `ℓ ≥ q (2 v_min² - d) - e`
    intro d hd _
    have hv1 := hbv d (by omega)
    have hv2 := hbv (d + 1) (by omega)
    have hpp : vmin * vmin ≤ rho5 (b d) * rho5 (b (d + 1)) :=
      mul_le_mul hv1 hv2 hvmin0 (rho5_nonneg _)
    have : q * (2 * vmin * vmin - dd) ≤ q * (2 * (rho5 (b d) * rho5 (b (d + 1))) - dd) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    simp only [hℓdef]
    linarith
  · -- at most `j + 1 ≤ r + 2` inserted demands
    have hsub : (range m).filter (fun d => ¬ (1 ≤ d ∧ d + 2 ≤ t)) ⊆ insert 0 (Ico (t - 1) m) := by
      intro d hd
      rw [mem_filter, mem_range] at hd
      rw [mem_insert, mem_Ico]
      omega
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    rw [Nat.card_Ico]; omega
  · push_cast
    have : (r : ℚ) ≤ q * rh := by linarith
    linarith
  · push_cast
    have hm := mul_nonneg hq.le h2
    have he1 : (I.e : ℚ) ≤ I.e * (q * I.u1) := le_mul_of_one_le_right he0 hqu
    linarith

/-- What a passing small-`κ` sub-box check says. -/
theorem smallkSubG_spec {sl : Built → ℚ} {I : Iv} {mdl : Model} {M : ℕ} {rl rh : ℚ}
    (h : smallkSubG sl I mdl M rl rh = true) :
    2 ≤ M ∧ (M : ℚ) + 2 ≤ ((1 - rh - 4 * I.u1) - (rl - rh - 4 * I.u1)) * I.q1 ∧
    rh + 2 * I.u1 ≤
      sl (buildTOnly ⟨mdl, I.u1, M, I.THR⟩ (rl - rh - 4 * I.u1, 1 - rh - 4 * I.u1) (Mid.H - rl)) ∧
    0 ≤ 2 * min (mdl.QU 0) (mdl.QT 0) * min (mdl.QU 0) (mdl.QT 0) - (Mid.H - rl)
      - I.e * I.u1 - (rh + 2 * I.u1) ∧
    0 ≤ I.q1 * min (mdl.QU 0) (mdl.QT 0) - (2 : ℚ) ^ (I.W - 1) - 1 / 3 - rh * I.q2 - 1 := by
  unfold smallkSubG ctxForM at h
  simp only at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hc'⟩ := h
    exact ⟨hc.1, hc.2.2, by linarith, hb, hc'⟩

/-- **`MidSmallKSound` is proved.** -/
theorem midSmallKSound : MidSmallKSound := by
  intro I hI hC mdl hV hP n hn A m hInst hk
  obtain ⟨hN1, -, hW⟩ := ivs_facts I hI
  have hnpos : 0 < n := by have := hn.1; omega
  have hDr := Dd_eq hInst.1 hInst.2.1
  set r := Rr n A with hrdef
  set k := kA A with hkdef
  set i := 1200 * r / n with hidef
  have hi1 : i * n ≤ 1200 * r := Nat.div_mul_le_self _ _
  have hi2 : 1200 * r < n * (i + 1) := Nat.lt_mul_div_succ _ hnpos
  have hi10 : i < 10 := by
    have h1 : i * n < 10 * n := by
      calc i * n ≤ 1200 * r := hi1
        _ < 10 * n := by omega
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨M, hM⟩ := hP i hi10
  obtain ⟨hM2, hMw, h1, h2, h3⟩ := smallkSubG_spec hM
  have hrh : min ((i : ℚ) / 200 + 1 / 200) Mid.H = ((i : ℚ) + 1) / 200 := by
    have : ((i : ℚ) + 1) ≤ 10 := by exact_mod_cast hi10
    rw [min_eq_left (by unfold Mid.H; linarith)]; ring
  rw [hrh] at h1 h2 h3 hMw
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  refine smallk_core hC hN1 hW hV hn hInst hk (rl := (i : ℚ) / 200) (rh := ((i : ℚ) + 1) / 200)
    (by positivity) ?_ ?_ hM2 (by linarith) h1 h2 h3
  · have : ((i * n : ℕ) : ℚ) ≤ ((1200 * r : ℕ) : ℚ) := by exact_mod_cast hi1
    push_cast at this
    linarith
  · have : ((1200 * r : ℕ) : ℚ) < ((n * (i + 1) : ℕ) : ℚ) := by exact_mod_cast hi2
    push_cast at this
    linarith

end Erdos883.MidSound
