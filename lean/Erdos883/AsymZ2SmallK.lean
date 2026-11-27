import Erdos883.AsymZ2Discard

/-!
# Theorem Z2 (G2), part 4: the small-`κ` regime for `n ≥ P7`

S1's TU strategy run on the **reduced set** `A' = A ∖ X`, `X` = bottom `D` of `A ∩ (T ∪ U)`
(adaptive discard, `AsymZ2Discard`): `u* = top unit of A'`, `τ_def ∈ T_{A'}` coprime to `u*`,
`t = min(m, |T_{A'}|)`, `j = m + 1 - t` bridges from `U_{A'}`; the budget `k = D + r + 1` pays
for the `D` discarded vertices.  The Hall list splits into
* the **base**: interior block pairs with both sockets `ρ₅ ≥ 1/2` — dominated by the capped
  window `ρ̃` and the `T`-only Cell-Lemma certificate for `mdlZ` (one kernel check for all
  `n ≥ P7`);
* **inserted** demands (`d = 0`, `d ≥ t - 1`, both sockets `ρ₅ ≥ 1/2`): `ℓ ≥ q(1/2 - 1/20) - n/400`;
* the **tail** `Θ` (a socket with `ρ₅ < 1/2`): good on its own (`tail_good`), `|Θ| ≤ 2 cR n`.
-/

namespace Erdos883.AsymZ2

open Finset Erdos883.Sieve Erdos883.Asym Erdos883.Assembly Erdos883.Link Erdos883.Cn
open Erdos883.Mid Erdos883.MidSound Erdos883.Cell Erdos883.Asym.Box

/-- Window of the block (`hi - lo = 1`). -/
def loZ : ℚ := -(1 / 20) - 4 * uwZ
def hiZ : ℚ := 1 - 1 / 20 - 4 * uwZ
/-- Error constant: `EZ · q · uwZ ≥ n/400`. -/
def EZ : ℚ := 92956
/-- Required slack: `1/20` (inserted demands, `k < q/20`) plus `2·10⁻⁵` (tail list). -/
def needZ : ℚ := 1 / 20 + 1 / 50000

lemma qu_ge {n : ℕ} (hn : 37182145 ≤ n) : 1 ≤ (n : ℚ) / 6 * uwZ := by
  unfold uwZ
  rw [show (n : ℚ) / 6 * (6 / 37182145) = n / 37182145 by ring, le_div_iff₀ (by norm_num)]
  have : (37182145 : ℚ) ≤ n := by exact_mod_cast hn
  linarith

lemma err_le {n : ℕ} (hn : 37182145 ≤ n) : (n : ℚ) / 400 ≤ EZ * ((n : ℚ) / 6) * uwZ := by
  unfold EZ uwZ
  have : (0 : ℚ) ≤ n := by positivity
  nlinarith

/-- `2^ω ≤ y` from `(20·2^ω)² ≤ n z²` with `n z ≤ 60 y`, `n ≥ 9` (all nonneg). -/
lemma pow_le_of_sq {w : ℕ} {n z y : ℚ} (hn : 9 ≤ n) (hz : 0 ≤ z) (hy : n * z ≤ 60 * y)
    (h : (20 * (2 : ℚ) ^ w) ^ 2 ≤ n * z ^ 2) : (2 : ℚ) ^ w ≤ y := by
  by_contra hlt
  push Not at hlt
  have h0 : (0 : ℚ) ≤ n * z := by positivity
  have h1 : n * z < 60 * 2 ^ w := lt_of_le_of_lt hy (by linarith)
  -- (20·2^w)² > (n z / 3)² ≥ n z² (n ≥ 9)
  have h2 : (n * z / 3) ^ 2 < (20 * 2 ^ w) ^ 2 := by
    have : n * z / 3 < 20 * 2 ^ w := by linarith
    exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
  have h3 : n * z ^ 2 ≤ (n * z / 3) ^ 2 := by
    have : (n * z / 3) ^ 2 = n * z ^ 2 * (n / 9) := by ring
    rw [this]
    have : (1 : ℚ) ≤ n / 9 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ n) (sq_nonneg z)]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Small `κ`, `n ≥ P7`, one instance**, given the single `T`-only certificate for `mdlZ`. -/
theorem smallk_tail_core {n : ℕ} (hn : 37182145 ≤ n) {A : Finset ℕ} {m : ℕ} (hI : Inst n A m)
    (hk : 120 * kA A < n) {M : ℕ} (hM2 : 2 ≤ M) (hMq : (M : ℚ) ≤ 6000000)
    (h1 : needZ + EZ * uwZ ≤
      slackPv K0 (buildTOnly ⟨mdlZ, uwZ, M, 0⟩ (loZ, hiZ) (1 / 20)) uwZ 0) :
    Supplies A m := by
  classical
  obtain ⟨hA, hcard, hm2, hmn⟩ := hI
  set q : ℚ := (n : ℚ) / 6 with hqdef
  set D := Dd n A with hDdef
  set r := Rr n A with hrdef
  set k := kA A with hkdef
  have hn0 : 0 < n := by omega
  have hnq : (37182145 : ℚ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by positivity
  have hDr : D + r + 1 = k := Dd_eq hA hcard
  have hkq : (k : ℚ) < q / 20 := by
    have : (k : ℚ) * 120 < n := by exact_mod_cast (show k * 120 < n by omega)
    rw [hqdef]; linarith
  have hqu : 1 ≤ q * uwZ := qu_ge hn
  have hEq : (n : ℚ) / 400 ≤ EZ * q * uwZ := err_le hn
  have hcR : cR = 14828 / 10 ^ 10 := rfl
  -- class sizes
  set a := (A.filter IsT).card with ha
  have hTA : a + r = (tts n).card := by rw [ha, filterT_eq hA]; exact card_TA n A
  have hTge := card_T_ge n
  have hTle := card_T_le n
  have hmq : (m : ℚ) ≤ q := by
    have : ((n / 6 : ℕ) : ℚ) ≤ (n : ℚ) / 6 := Nat.cast_div_le
    have h' : (m : ℚ) ≤ ((n / 6 : ℕ) : ℚ) := by exact_mod_cast hmn
    linarith
  have hmT : m ≤ (tts n).card := by
    have : (m : ℚ) < (tts n).card + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  -- the discard
  have hS0 : (S0 A).card = a + k := S0_card A
  have hDS : D ≤ (S0 A).card := by omega
  set A' := Ared A D with hA'def
  have hA'A : A' ⊆ A := Ared_sub A D
  set a' := (A'.filter IsT).card with ha'
  set k' := (A'.filter IsU).card with hk'
  have hdc : a' + k' + D = a + k := discard_card hDS
  have ha'a : a' ≤ a := card_le_card (filter_Ared_sub A D IsT)
  have hk'k : k' ≤ k := card_le_card (filter_Ared_sub A D IsU)
  have hkept : ∀ y ∈ A', IsT y ∨ IsU y → (D : ℚ) + 1 ≤ Rcnt n (rho5 y) :=
    fun y hy hc => kept_rcnt hA (mem_W0_of hy hc)
  have hA'n : A' ⊆ Icc 1 n := hA'A.trans hA
  -- `u*`
  have hk'1 : 1 ≤ k' := by omega
  have hne : (A'.filter IsU).Nonempty := by rw [← card_pos]; omega
  set ustar := topEl (A'.filter IsU) hne with hustar
  have hustarA : ustar ∈ A' ∧ IsU ustar := mem_filter.1 (topEl_mem _ hne)
  obtain ⟨hu0, hun⟩ := pos_of_mem hA'n hustarA.1
  set s := rho5 ustar with hsdef
  have hs0 : 0 ≤ s := rho5_nonneg _
  have hs1 : s ≤ 1 := rho5_le_one _
  -- the defect partner `τ_def ∈ T_{A'}` coprime to `u*`
  have hpc := tu_partner_count (n := n) (A := A) (x := 0) hu0 (coprime6_of_U hustarA.2)
    (rs := s) le_rfl (W := omega5 ustar) le_rfl
  have hempty : ((tts n).filter fun τ => rho5 τ < 0) = ∅ :=
    filter_eq_empty_iff.2 (fun x _ => not_lt.2 (rho5_nonneg x))
  rw [hempty, card_empty, Nat.cast_zero] at hpc
  have hω := two_pow_omega_sq hn hu0 hun
  set PA := A.filter fun τ => IsT τ ∧ Nat.Coprime ustar τ ∧ 0 ≤ rho5 τ with hPA
  set PA' := A'.filter fun τ => IsT τ ∧ Nat.Coprime ustar τ ∧ 0 ≤ rho5 τ with hPA'
  have hPsub : PA ⊆ PA' ∪ ((A.filter IsT) \ (A'.filter IsT)) := by
    intro x hx
    rw [hPA, mem_filter] at hx
    rw [mem_union, mem_sdiff, mem_filter, mem_filter, mem_filter]
    by_cases hxA : x ∈ A'
    · exact Or.inl ⟨hxA, hx.2⟩
    · exact Or.inr ⟨⟨hx.1, hx.2.1⟩, fun h => hxA h.1⟩
  have hPcard : (PA.card : ℚ) ≤ PA'.card + (a - a' : ℕ) := by
    have h := (card_le_card hPsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (filter_Ared_sub A D IsT)] at h
    exact_mod_cast h
  have hpos : 0 < PA'.card := by
    have hrD : ((r + (a - a') : ℕ) : ℚ) ≤ k - 1 := by
      have : r + (a - a') ≤ k - 1 := by omega
      have h' : ((r + (a - a') : ℕ) : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h' ⊢; linarith
    by_cases hsh : 1 / 2 ≤ s
    · -- `ρ(u*) ≥ 1/2`
      have h2w : (2 : ℚ) ^ omega5 ustar ≤ q / 10 :=
        pow_le_of_sq (n := (n : ℚ)) (z := 1) (y := q / 10) (by linarith) (by norm_num) (by rw [hqdef]; linarith)
          (calc (20 * (2 : ℚ) ^ omega5 ustar) ^ 2 ≤ n * s ^ 2 := hω
            _ ≤ n * 1 ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      have : (0 : ℚ) < PA'.card := by push_cast at hrD; nlinarith
      exact_mod_cast this
    · -- `ρ(u*) < 1/2`: few units, and `q s` is large
      push Not at hsh
      have hDk := hkept ustar hustarA.1 (Or.inr hustarA.2)
      have hk'R : (k' : ℚ) ≤ Rcnt n s := by
        have : k' ≤ Rcnt n s := by
          apply card_le_card
          intro x hx
          have hxA := mem_filter.1 hx
          rw [mem_filter]
          exact ⟨hA'n hxA.1, Or.inr hxA.2, rho_le_topEl hne hx⟩
        exact_mod_cast this
      have hR := rcnt_bound n hs0
      have hR1 : (2 * s) ^ 69 ≤ (2 * s) ^ 1 := pow69_le hs0 hsh.le (by norm_num)
      have hRs : (Rcnt n s : ℚ) ≤ 12 * cR * q * s := by
        have : cR * n * (2 * s) ^ 69 ≤ cR * n * (2 * s) ^ 1 :=
          mul_le_mul_of_nonneg_left hR1 (by rw [hcR]; positivity)
        rw [hqdef]; nlinarith
      have hkk : (k : ℚ) ≤ k' + D := by
        have : k ≤ k' + D := by omega
        exact_mod_cast this
      have hqs : 1 / (12 * cR) ≤ q * s := by
        rw [hcR, div_le_iff₀ (by norm_num)]; nlinarith
      have h2w : (2 : ℚ) ^ omega5 ustar ≤ q * s / 10 :=
        pow_le_of_sq (n := (n : ℚ)) (z := s) (y := q * s / 10) (by linarith) hs0
          (by rw [hqdef]; nlinarith) hω
      have : (0 : ℚ) < PA'.card := by
        push_cast at hrD
        rw [hcR] at hRs hqs
        nlinarith
      exact_mod_cast this
  obtain ⟨τd, hτd⟩ := card_pos.1 hpos
  obtain ⟨hτdA, hτdT, hdef, -⟩ := mem_filter.1 hτd
  have hτdTA : τd ∈ A'.filter IsT := mem_filter.2 ⟨hτdA, hτdT⟩
  have ha'1 : 1 ≤ a' := card_pos.2 ⟨τd, hτdTA⟩
  -- the split
  set t := min m a' with htdef
  set j := m + 1 - t with hjdef
  have ht1 : 1 ≤ t := le_min (by omega) ha'1
  have hj1 : 1 ≤ j := by omega
  have htj : t + j = m + 1 := by omega
  have hjk : j ≤ k' := by
    rcases le_total m a' with h | h
    · have : t = m := min_eq_left h
      omega
    · have : t = a' := min_eq_right h
      omega
  have hBW : j - 1 ≤ ((A'.filter IsU) \ {topEl (A'.filter IsU) hne}).card := by
    rw [card_UA_erase]; unfold kA; omega
  have hTB : t - 1 ≤ ((A'.filter IsT) \ {τd}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hτdTA), card_singleton]; omega
  set S' := tuStrat hne τd t j false ht1 hj1 htj hτdA hτdT hdef hBW hTB with hS'
  set S := TUStrategy.mono hA'A S' with hS
  refine Or.inl ⟨S, fun d => (S.demands d).card, fun d _ => le_rfl, ?_⟩
  -- sockets
  set b := bTU S.t S.τ S.w with hb
  have hcls' := tu_cls S'
  have hB : Sockets n m b := tu_sockets hA S
  have hused : ∀ i ≤ m, rho5 (b i) < 1 / 2 → (D : ℚ) + 1 ≤ Rcnt n (rho5 (b i)) :=
    fun i hi _ => hkept (b i) (hcls' i hi).1 (hcls' i hi).2.1
  -- lower bounds
  set ℓ : ℕ → ℚ := fun d => 2 * q * (rho5 (b d) * rho5 (b (d + 1))) - D
    - 2 ^ omega5 (b d * b (d + 1)) with hℓdef
  have hℓ : ∀ d < m, ℓ d ≤ (S.demands d).card := fun d hd => tu_demand_ge hA hn0 S d hd
  have herr : ∀ d < m, 400 * (2 : ℚ) ^ omega5 (b d * b (d + 1)) ≤
      n * (rho5 (b d) * rho5 (b (d + 1))) := by
    intro d hd
    obtain ⟨ha0, han⟩ := pos_of_mem hA (tu_cls S d hd.le).1
    obtain ⟨hb0, hbn⟩ := pos_of_mem hA (tu_cls S (d + 1) hd).1
    exact pow_omega_pair_le hn ha0 hb0 han hbn
  have hP01 : ∀ d, 0 ≤ rho5 (b d) * rho5 (b (d + 1)) ∧ rho5 (b d) * rho5 (b (d + 1)) ≤ 1 :=
    fun d => ⟨mul_nonneg (rho5_nonneg _) (rho5_nonneg _),
      mul_le_one₀ (rho5_le_one _) (rho5_nonneg _) (rho5_le_one _)⟩
  have hDq : (D : ℚ) < q / 20 := by
    have : (D : ℚ) < k := by exact_mod_cast (show D < k by omega)
    linarith
  -- tail demands
  have htail : ∀ d < m, TailD b d →
      (397 / 200) * ((n : ℚ) / 6) * (rho5 (b d) * rho5 (b (d + 1))) - D ≤ ℓ d := by
    intro d hd _
    have h := herr d hd
    simp only [hℓdef]
    rw [← hqdef]
    have hn6 : (n : ℚ) = 6 * q := by rw [hqdef]; ring
    rw [hn6] at h
    nlinarith
  have hTm : (((range m).filter (TailD b)).card : ℚ) ≤ 2 * cR * n := tail_total hB
  -- the base list
  set TB := (A'.filter IsT) \ {τd} with hTBdef
  set N := t - 1 with hNdef
  set x : ℕ → ℚ := zwinT TB N with hxdef
  have hbpos : ∀ i, 1 ≤ i → i < t → b i = wget TB N (ilIdx N (i - 1)) := by
    intro i hi1 hi2
    rw [hb]; unfold bTU
    rw [ite_eq_left (show i < S.t from hi2)]
    show tuTau TB τd t false i = _
    rw [tu_τ_pos hi1]; rfl
  have hbase_le : ∀ d, 1 ≤ d → d + 2 ≤ t → ¬ TailD b d →
      q * Cell.pairLB (phiT (1 / 20)) x N (d - 1) - EZ * q * uwZ ≤ ℓ d := by
    intro d hd1 hd2 hnt
    unfold TailD at hnt
    push Not at hnt
    have e1 : x (ilIdx N (d - 1)) = rho5 (b d) := by
      have hbd := hbpos d hd1 (by omega)
      show rhoT (wget TB N (ilIdx N (d - 1))) = _
      rw [← hbd]; exact rhoT_eq hnt.1
    have e2 : x (ilIdx N (d - 1 + 1)) = rho5 (b (d + 1)) := by
      have hbd := hbpos (d + 1) (by omega) (by omega)
      rw [show d + 1 - 1 = d - 1 + 1 by omega] at hbd
      show rhoT (wget TB N (ilIdx N (d - 1 + 1))) = _
      rw [← hbd]; exact rhoT_eq hnt.2
    unfold Cell.pairLB
    rw [e1, e2, phiT_of_nonneg (rho5_nonneg _) (rho5_nonneg _)]
    have := herr d (by omega)
    have h01 := hP01 d
    simp only [hℓdef]
    nlinarith
  have hsubT : A'.filter IsT ⊆ tts n := by
    intro y hy
    rw [mem_filter] at hy
    rw [mem_tts]; exact ⟨hA'n hy.1, hy.2⟩
  have hKN : N ≤ TB.card := by
    rw [hTBdef, card_sdiff_of_subset (singleton_subset_iff.2 hτdTA), card_singleton]; omega
  have ha'q : q - q / 20 - 1 / 3 < a' - 1 := by
    have h1' : ((a + r : ℕ) : ℚ) = (tts n).card := by exact_mod_cast hTA
    have h2' : ((a' + k' + D : ℕ) : ℚ) = ((a + k : ℕ) : ℚ) := by exact_mod_cast hdc
    have h3' : (k' : ℚ) ≤ k := by exact_mod_cast hk'k
    have h4' : ((D + r + 1 : ℕ) : ℚ) = k := by exact_mod_cast hDr
    push_cast at h1' h2' h4'
    linarith
  have hposw : (loZ + (hiZ - loZ)) * q ≤ ((A'.filter IsT).card : ℚ) - ({τd} : Finset ℕ).card := by
    rw [card_singleton, show loZ + (hiZ - loZ) = hiZ by ring]
    unfold hiZ
    push_cast
    nlinarith
  have hH1 := zwinT_H1 hsubT hKN (mdlZ_qvalid_T hn) hq hposw
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hgood := tonly_dgood ⟨mdlZ, uwZ, M, 0⟩ hM2 mdlZ_QT_mono mdlZ_QT_nonneg
    (lo := loZ) (hi := hiZ) (dE := 1 / 20) (uw := uwZ) (e := 0) (need := needZ + EZ * uwZ)
    (q := q) (by unfold loZ hiZ; linarith) hq hqu le_rfl
    (by
      show 1 ≤ (hiZ - loZ) / M * q
      rw [show hiZ - loZ = 1 by unfold hiZ loZ; ring, div_mul_eq_mul_div, le_div_iff₀ hMpos,
        one_mul, one_mul]
      rw [hqdef]; linarith)
    h1 (N := N)
    (by
      rw [show hiZ - loZ = 1 by unfold hiZ loZ; ring, one_mul]
      have : (N : ℚ) ≤ a' := by exact_mod_cast (show N ≤ a' by omega)
      have h1' : ((a + r : ℕ) : ℚ) = (tts n).card := by exact_mod_cast hTA
      have : (a' : ℚ) ≤ a := by exact_mod_cast ha'a
      push_cast at h1'
      have : (0 : ℚ) ≤ r := Nat.cast_nonneg _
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
  have hσ : EZ * q * uwZ ≤ q * (needZ + EZ * uwZ) + 0 + 21 := by
    unfold needZ; nlinarith
  have hgood' := hgood.map_sub hσ
  rw [Multiset.map_map, Multiset.map_coe, List.map_map,
    show q * (needZ + EZ * uwZ) + 0 + 21 - EZ * q * uwZ = q * needZ + 21 by ring] at hgood'
  refine goodList_of_split3 (P := fun d => (1 ≤ d ∧ d + 2 ≤ t) ∧ ¬ TailD b d) (Θ := TailD b)
    (Δ := q * needZ + 21) (I0 := q * (1 / 2 - 1 / 20) - EZ * q * uwZ) (S := k + 1)
    (Tm := ((range m).filter (TailD b)).card) hℓ ?_ ?_ ?_
    (fun v => tail_good hB hused htail v) le_rfl ?_ ?_
  · -- base
    intro v
    have hdich := dichotomy_of_dgood hgood' v
    have hle : ((range m).filter (fun d => ((1 ≤ d ∧ d + 2 ≤ t) ∧ ¬ TailD b d) ∧ ℓ d ≤ v)).card ≤
        ((range (N - 1)).filter (fun k => ((fun l => max 0 (l - EZ * q * uwZ)) ∘ (fun l => q * l))
          (Cell.pairLB (phiT (1 / 20)) x N k) < (v : ℚ) + 1)).card := by
      apply card_le_card_of_injOn (fun d => d - 1)
      · intro d hd
        rw [coe_filter] at hd
        obtain ⟨-, ⟨⟨hd1, hd2⟩, hnt⟩, hdv⟩ := hd
        rw [coe_filter]
        refine ⟨mem_range.2 (show d - 1 < N - 1 by omega), ?_⟩
        have := hbase_le d hd1 hd2 hnt
        simp only [Function.comp]
        have : (0 : ℚ) ≤ v := Nat.cast_nonneg _
        rw [max_lt_iff]; constructor <;> linarith
      · intro d hd d' hd' h
        rw [coe_filter] at hd hd'
        obtain ⟨-, ⟨⟨hd1, -⟩, -⟩, -⟩ := hd
        obtain ⟨-, ⟨⟨hd1', -⟩, -⟩, -⟩ := hd'
        have h' : d - 1 = d' - 1 := h
        omega
    rcases hdich with h0 | hlt
    · left; exact Nat.le_zero.1 (hle.trans (le_of_eq h0))
    · right
      have h3 : (((range m).filter (fun d => ((1 ≤ d ∧ d + 2 ≤ t) ∧ ¬ TailD b d) ∧ ℓ d ≤ v)).card
          : ℚ) ≤ ((range (N - 1)).filter (fun k => ((fun l => max 0 (l - EZ * q * uwZ)) ∘
            (fun l => q * l)) (Cell.pairLB (phiT (1 / 20)) x N k) < (v : ℚ) + 1)).card := by
        exact_mod_cast hle
      calc _ ≤ (((range (N - 1)).filter (fun k => ((fun l => max 0 (l - EZ * q * uwZ)) ∘
            (fun l => q * l)) (Cell.pairLB (phiT (1 / 20)) x N k) < (v : ℚ) + 1)).card : ℚ)
            + (q * needZ + 21) := by linarith
        _ < v + 1 := hlt
  · -- inserted demands
    intro d hd _ hnt
    unfold TailD at hnt
    push Not at hnt
    have := herr d hd
    have hpp : (1 / 4 : ℚ) ≤ rho5 (b d) * rho5 (b (d + 1)) := by nlinarith
    have h01 := hP01 d
    simp only [hℓdef]
    have : (n : ℚ) = 6 * q := by rw [hqdef]; ring
    nlinarith
  · -- at most `j + 1 ≤ k + 1` of them
    have hsub : (range m).filter (fun d => ¬ ((1 ≤ d ∧ d + 2 ≤ t) ∧ ¬ TailD b d) ∧ ¬ TailD b d) ⊆
        insert 0 (Ico (t - 1) m) := by
      intro d hd
      rw [mem_filter, mem_range] at hd
      rw [mem_insert, mem_Ico]
      by_contra hc
      exact hd.2.1 ⟨by omega, hd.2.2⟩
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    rw [Nat.card_Ico]; omega
  · push_cast
    have : (n : ℚ) = 6 * q := by rw [hqdef]; ring
    unfold needZ
    rw [hcR] at hTm
    nlinarith
  · push_cast
    have : (n : ℚ) = 6 * q := by rw [hqdef]; ring
    rw [hcR] at hTm
    have hEu : EZ * q * uwZ ≤ q / 50 := by unfold EZ uwZ; nlinarith
    nlinarith

end Erdos883.AsymZ2
