import Erdos883.AsymSpec
import Erdos883.TheoremP

/-!
# Asymptotic certificate: proved parts (L14)

* `lemmaC_holds`        : Lemma C.
* `crtUnits_holds`, `crtT_holds` : ingredient (i) (from `AsymCRT`, kernel-checked L1 constant).
* `rho5_eq_mul`, `certV_le_rho5` : `ρ₅ = ρ31(sig)·h`; `cert ≤ ρ₅` off `Z1 ∪ Z2`.
* `quantileU_of_rankin`, `quantileT_of_rankin`, `rhoQuantileU_of_rankin`,
  `rhoQuantileT_of_rankin` : ingredient (ii) from (i) + (iii).
* `asymReduction_holds : AsymReduction` — the four regimes imply `∀ n ≥ 81578, StatementAt n`
  (reduction to `|A| = f(n)+1`, triangle case via Theorem P, box cover of the parameter space).
* `boxReduction_holds : BoxReduction` — certificate + soundness + plateau cover give the box
  regime (via Lemma G and cycle assembly).
* `plateauCover_of_tail` — the four finite plateaus of `PlateauCover` (W2/W breakpoints,
  kernel-checked) reduce `PlateauCover` to its tail `n ≥ 7,159,295`.
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn

/-! ## Lemma C -/

theorem lemmaC_holds : LemmaC := by
  intro S val q F h x _
  exact h (val x)

/-! ## (i) -/

theorem crtUnits_holds : CRTUnits := crt_units_thr

theorem crtT_holds : CRTT := fun n t => (crt_T_thr n t).trans (by norm_num)

/-! ## `ρ₅ = ρ31 · h` and `cert ≤ ρ₅` -/

lemma prime_le31_mem {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h31 : p ≤ 31) : p ∈ P31 := by
  have : p ∈ Finset.Icc 5 31 := Finset.mem_Icc.2 ⟨h5, h31⟩
  have key : ∀ p ∈ Finset.Icc 5 31, p.Prime → p ∈ P31 := by decide
  exact key p this hp

lemma P5_split (x : ℕ) (hx : x ≠ 0) :
    P5 x = sig x ∪ (P5 x).filter (31 < ·) ∧ Disjoint (sig x) ((P5 x).filter (31 < ·)) := by
  constructor
  · ext p
    simp only [mem_union, mem_filter, sig, mem_P5]
    constructor
    · rintro ⟨hp, hd, hx0, h5⟩
      by_cases h31 : p ≤ 31
      · exact Or.inl ⟨prime_le31_mem hp h5 h31, hd⟩
      · exact Or.inr ⟨⟨hp, hd, hx0, h5⟩, by omega⟩
    · rintro (⟨hP, hd⟩ | ⟨h, _⟩)
      · exact ⟨P31_prime p hP, hd, hx, P31_ge5 p hP⟩
      · exact h
  · rw [disjoint_left]
    intro p hp hp'
    have h1 := P31_ge5 p (mem_filter.1 hp).1
    have h2 := (mem_filter.1 hp').2
    have : p ≤ 31 := by
      have hP := (mem_filter.1 hp).1
      simp only [P31, ps31, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
        mem_singleton] at hP
      omega
    omega

theorem rho5_eq_mul (x : ℕ) (hx : x ≠ 0) : rho5 x = rhoS (sig x) * hTail x := by
  obtain ⟨h1, h2⟩ := P5_split x hx
  unfold rho5 hTail rhoS
  conv_lhs => rw [h1]
  rw [prod_union h2]

theorem certV_le_rho5 {x : ℕ} (hx : x ≠ 0) (hZ : ¬ Zexc x) : certV x ≤ rho5 x := by
  unfold certV
  rw [if_neg hZ]
  unfold Zexc at hZ
  push Not at hZ
  rw [rho5_eq_mul x hx]
  have h0 : 0 ≤ rhoS (sig x) := rhoS_nonneg _
  apply max_le
  · rw [← rho5_eq_mul x hx]; exact hZ.1
  · nlinarith [hZ.2]

lemma half_le_certV (x : ℕ) : 1 / 2 ≤ certV x := by
  unfold certV; split_ifs
  · exact le_refl _
  · exact le_max_left _ _

lemma sig_mem_thrFam_of {x : ℕ} {y : ℚ} (h : 9 / 10 * rhoS (sig x) ≤ y) :
    sig x ∈ thrFam (10 / 9 * y) := by
  unfold thrFam
  rw [mem_filter, mem_powerset]
  exact ⟨sig_subset x, by linarith⟩

/-! ## (ii) from (i) + (iii) -/

/-- Generic: the count of `P`-elements with `certV ≤ y` (resp. `ρ₅ < θ`) is at most the count
of `Z1 ∪ Z2` plus the CRT count of `sig ∈ thrFam(10y/9)`. -/
lemma count_split (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (C : ℕ → Prop) [DecidablePred C]
    (t : ℚ) (hC : ∀ x ∈ Icc 1 n, P x → C x → ¬ Zexc x → sig x ∈ thrFam t) :
    (#{x ∈ Icc 1 n | P x ∧ C x} : ℚ) ≤
      (#{x ∈ Icc 1 n | P x ∧ Zexc x} : ℚ) + (cntF n P (thrFam t) : ℚ) := by
  have hsub : {x ∈ Icc 1 n | P x ∧ C x} ⊆
      {x ∈ Icc 1 n | P x ∧ Zexc x} ∪ {x ∈ Icc 1 n | P x ∧ sig x ∈ thrFam t} := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_filter]
    by_cases hZ : Zexc x
    · exact Or.inl ⟨hx.1, hx.2.1, hZ⟩
    · exact Or.inr ⟨hx.1, hx.2.1, hC x hx.1 hx.2.1 hx.2.2 hZ⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  unfold cntF
  exact_mod_cast this

theorem quantileU_of_rankin {ε : ℚ} (hR : RankinZ ε) : QuantileU ε := by
  intro n y hn
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  by_cases hy : y < 1 / 2
  · have : {x ∈ Icc 1 n | Uc x ∧ certV x ≤ y} = ∅ := by
      apply filter_false_of_mem
      intro x _ ⟨_, h⟩
      linarith [half_le_certV x]
    rw [this, card_empty, Nat.cast_zero]; unfold FU; rw [if_pos hy, mul_zero]
  · have h1 := count_split n Uc (fun x => certV x ≤ y) (10 / 9 * y) (by
      intro x hx _ hc hZ
      apply sig_mem_thrFam_of
      have : certV x = max (1 / 2) (9 / 10 * rhoS (sig x)) := by unfold certV; rw [if_neg hZ]
      rw [this] at hc
      exact (le_max_right _ _).trans hc)
    have h2 := (hR n).1
    have h3 := crt_units_thr n (10 / 9 * y)
    rw [abs_le] at h3
    unfold FU; rw [if_neg hy]
    have e : (n / 6 : ℚ) * (6 * ε + 533 * (6 / (n:ℚ)) + 2 * mass (thrFam (10 / 9 * y))) =
        ε * n + 533 + (n / 3 : ℚ) * mass (thrFam (10 / 9 * y)) := by
      field_simp
      try ring
    rw [e]; linarith [h3.2]

theorem quantileT_of_rankin {ε : ℚ} (hR : RankinZ ε) : QuantileT ε := by
  intro n y hn
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  by_cases hy : y < 1 / 2
  · have : {x ∈ Icc 1 n | Tc x ∧ certV x ≤ y} = ∅ := by
      apply filter_false_of_mem
      intro x _ ⟨_, h⟩
      linarith [half_le_certV x]
    rw [this, card_empty, Nat.cast_zero]; unfold FT; rw [if_pos hy, mul_zero]
  · have h1 := count_split n Tc (fun x => certV x ≤ y) (10 / 9 * y) (by
      intro x hx _ hc hZ
      apply sig_mem_thrFam_of
      have : certV x = max (1 / 2) (9 / 10 * rhoS (sig x)) := by unfold certV; rw [if_neg hZ]
      rw [this] at hc
      exact (le_max_right _ _).trans hc)
    have h2 := (hR n).2
    have h3 := crt_T_thr n (10 / 9 * y)
    rw [abs_le] at h3
    unfold FT; rw [if_neg hy]
    have e : (n / 6 : ℚ) * (6 * ε + 799 * (6 / (n:ℚ)) + mass (thrFam (10 / 9 * y))) =
        ε * n + 799 + (n / 6 : ℚ) * mass (thrFam (10 / 9 * y)) := by
      field_simp
      try ring
    rw [e]; linarith [h3.2]

theorem rhoQuantileU_of_rankin {ε : ℚ} (hR : RankinZ ε) : RhoQuantileU ε := by
  intro n θ
  have h1 := count_split n Uc (fun x => rho5 x < θ) (10 / 9 * θ) (by
    intro x hx _ hc hZ
    apply sig_mem_thrFam_of
    have hx0 : x ≠ 0 := by have := (mem_Icc.1 hx).1; omega
    have := certV_le_rho5 hx0 hZ
    have h' : certV x = max (1 / 2) (9 / 10 * rhoS (sig x)) := by unfold certV; rw [if_neg hZ]
    rw [h'] at this
    linarith [le_max_right (1 / 2 : ℚ) (9 / 10 * rhoS (sig x))])
  have h2 := (hR n).1
  have h3 := crt_units_thr n (10 / 9 * θ)
  rw [abs_le] at h3
  have e : (ε + mass (thrFam (10 / 9 * θ)) / 3) * n + 533 =
      ε * n + 533 + (n / 3 : ℚ) * mass (thrFam (10 / 9 * θ)) := by ring
  rw [e]; linarith [h3.2]

theorem rhoQuantileT_of_rankin {ε : ℚ} (hR : RankinZ ε) : RhoQuantileT ε := by
  intro n θ
  have h1 := count_split n Tc (fun x => rho5 x < θ) (10 / 9 * θ) (by
    intro x hx _ hc hZ
    apply sig_mem_thrFam_of
    have hx0 : x ≠ 0 := by have := (mem_Icc.1 hx).1; omega
    have := certV_le_rho5 hx0 hZ
    have h' : certV x = max (1 / 2) (9 / 10 * rhoS (sig x)) := by unfold certV; rw [if_neg hZ]
    rw [h'] at this
    linarith [le_max_right (1 / 2 : ℚ) (9 / 10 * rhoS (sig x))])
  have h2 := (hR n).2
  have h3 := crt_T_thr n (10 / 9 * θ)
  rw [abs_le] at h3
  have e : (ε + mass (thrFam (10 / 9 * θ)) / 6) * n + 400 =
      ε * n + 400 + (n / 6 : ℚ) * mass (thrFam (10 / 9 * θ)) := by ring
  rw [e]; linarith [h3.2]

/-- `RankinZ` from separate bounds on `{ρ₅ ≤ 1/2}` and `{h ≤ 9/10}`. -/
theorem rankinZ_of (c1 c2 : ℚ)
    (h1 : ∀ n, (#{x ∈ Icc 1 n | Uc x ∧ rho5 x ≤ 1 / 2} : ℚ) ≤ c1 * n ∧
      (#{x ∈ Icc 1 n | Tc x ∧ rho5 x ≤ 1 / 2} : ℚ) ≤ c1 * n)
    (h2 : ∀ n, (#{x ∈ Icc 1 n | Uc x ∧ hTail x ≤ 9 / 10} : ℚ) ≤ c2 * n ∧
      (#{x ∈ Icc 1 n | Tc x ∧ hTail x ≤ 9 / 10} : ℚ) ≤ c2 * n) :
    RankinZ (c1 + c2) := by
  intro n
  have key : ∀ (P : ℕ → Prop) [DecidablePred P],
      (#{x ∈ Icc 1 n | P x ∧ Zexc x} : ℚ) ≤
        #{x ∈ Icc 1 n | P x ∧ rho5 x ≤ 1 / 2} + #{x ∈ Icc 1 n | P x ∧ hTail x ≤ 9 / 10} := by
    intro P _
    have hsub : {x ∈ Icc 1 n | P x ∧ Zexc x} ⊆
        {x ∈ Icc 1 n | P x ∧ rho5 x ≤ 1 / 2} ∪ {x ∈ Icc 1 n | P x ∧ hTail x ≤ 9 / 10} := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_union, mem_filter, mem_filter]
      have hz := hx.2.2
      unfold Zexc at hz
      rcases hz with h | h
      · exact Or.inl ⟨hx.1, hx.2.1, h.le⟩
      · exact Or.inr ⟨hx.1, hx.2.1, h.le⟩
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  constructor
  · have := key Uc; linarith [(h1 n).1, (h2 n).1]
  · have := key Tc; linarith [(h1 n).2, (h2 n).2]

/-! ## The top-level reduction -/

lemma hasCycle_mono' {A B : Finset ℕ} {k : ℕ} (h : A ⊆ B) (hA : HasCycle A k) : HasCycle B k := by
  obtain ⟨c, hi, hm, hc⟩ := hA
  exact ⟨c, hi, fun i => h (hm i), hc⟩

/-- Every instance with `1/20 ≤ κ ≤ 2`, `ρ_T ≤ 1` lies in some grid box. -/
theorem exists_box (n : ℕ) (A : Finset ℕ) (m : ℕ) (hn : 0 < n) (hI : Inst n A m)
    (hk1 : n ≤ 120 * kA A) (hk2 : 3 * kA A ≤ n) (hr : 6 * Rr n A ≤ n) :
    ∃ ia ib ic, GridBox ia ib ic ∧ InBox n A m ia ib ic := by
  obtain ⟨hA, hc, hm2, hmn⟩ := hI
  have hkc := key_count hA (by omega)
  set k := kA A with hkdef
  set r := Rr n A
  have hrk : r < k := by
    have : Dd n A + Rr n A + 1 ≤ (A.filter IsU).card := hkc
    unfold kA at hkdef; omega
  have h6m : 6 * m ≤ n := by have := Nat.div_mul_le_self n 6; omega
  -- floor facts
  have fk1 := Nat.div_mul_le_self (120 * k) n
  have fk2 := Nat.lt_div_mul_add (a := 120 * k) hn
  have fr1 := Nat.div_mul_le_self (120 * r) n
  have fr2 := Nat.lt_div_mul_add (a := 120 * r) hn
  have fm1 := Nat.div_mul_le_self (120 * m + n - 1) n
  have fm2 := Nat.lt_div_mul_add (a := 120 * m + n - 1) hn
  set Qk := 120 * k / n
  set Qr := 120 * r / n
  set Qm := (120 * m + n - 1) / n
  have hQk1 : 1 ≤ Qk := (Nat.le_div_iff_mul_le hn).2 (by omega)
  have hQrk : Qr ≤ Qk := Nat.div_le_div_right (by omega)
  have hQm1 : 1 ≤ Qm := (Nat.le_div_iff_mul_le hn).2 (by omega)
  have hQm20 : Qm ≤ 20 := by
    by_contra h
    push Not at h
    have : 21 * n ≤ Qm * n := Nat.mul_le_mul_right n h
    omega
  refine ⟨min Qk 39, min Qr 19, Qm - 1, ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc min Qk 39 * n ≤ Qk * n := Nat.mul_le_mul_right n (min_le_left _ _)
      _ ≤ 120 * k := fk1
  · rcases le_or_gt Qk 39 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h.le]; omega
  · calc min Qr 19 * n ≤ Qr * n := Nat.mul_le_mul_right n (min_le_left _ _)
      _ ≤ 120 * r := fr1
  · rcases le_or_gt Qr 19 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h.le]; omega
  · have : (Qm - 1) * n + n = Qm * n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hQm1]
    omega
  · rw [Nat.sub_add_cancel hQm1]; omega

/-- **The reduction**: the four regimes imply `∀ n ≥ 81578, StatementAt n`. -/
theorem asymReduction_holds : AsymReduction := by
  intro hS hSt hB hBd n hn A hA hc m hm1 hmn
  have hn0 : 0 < n := by unfold n0 at hn; omega
  obtain ⟨A', hA'A, hA'c⟩ := exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  apply hasCycle_mono' hA'A
  have hA'sub : A' ⊆ Icc 1 n := hA'A.trans hA
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · exact mainConjectureAt_one n A' hA'sub (by omega) hmn
  have hI : Inst n A' m := ⟨hA'sub, hA'c, hm2, hmn⟩
  by_cases hsmall : 120 * kA A' < n
  · exact hS n hn A' m hI hsmall
  by_cases hbd : n < 3 * kA A' ∨ n < 6 * Rr n A'
  · exact hBd n hn A' m hI hbd
  push Not at hsmall hbd
  obtain ⟨ia, ib, ic, hg, hin⟩ := exists_box n A' m hn0 hI hsmall hbd.1 hbd.2
  by_cases hstrip : StripBox ia ib ic
  · exact hSt n hn A' m hI ia ib ic hg hstrip hin
  · exact hB n hn A' m hI ia ib ic hg hstrip hin

/-- **Box regime reduction.** -/
theorem boxReduction_holds : BoxReduction := by
  intro hcert hsound hcov n hn A m hI ia ib ic hg hns hin
  obtain ⟨p, hp, hpn, hok, hz⟩ := hcov n hn
  exact hasCycle_of_supplies lemmaGStatement_holds
    (hsound p hp (hcert p hp) n hpn hok hz A m hI ia ib ic hg hns hin)

/-! ## Plateau facts (finite plateaus) -/

theorem not_split_187890 : ¬ Split 187890 9 := by decide +kernel
theorem not_split_1113958 : ¬ Split 1113958 10 := by decide +kernel
theorem not_split_7159294 : ¬ Split 7159294 11 := by decide +kernel

lemma omega_pair_le {n N m : ℕ} (hm : m ≤ K) (hns : ¬ Split N m) (hnN : n ≤ N) (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (han : a ≤ n) (hbn : b ≤ n) : omega5 (a * b) + 1 ≤ m :=
  omega5_mul_lt_of_not_split N m hm hns a b ha hb (han.trans hnN) (hbn.trans hnN)

lemma omega_one_le5 {n : ℕ} (hn : n < 1616615) (a : ℕ) (ha : a ≠ 0) (han : a ≤ n) :
    omega5 a ≤ 5 :=
  Nat.lt_succ_iff.1 (omega5_lt_of_prod_gt n 6 (by decide) (by
    have : (∏ i ∈ range 6, L i) = 1616615 := by decide +kernel
    omega) a ha han)

lemma omega_one_le6 {n : ℕ} (hn : n < 37182145) (a : ℕ) (ha : a ≠ 0) (han : a ≤ n) :
    omega5 a ≤ 6 :=
  Nat.lt_succ_iff.1 (omega5_lt_of_prod_gt n 7 (by decide) (by
    have : (∏ i ∈ range 7, L i) = 37182145 := by decide +kernel
    omega) a ha han)

lemma pow_le_of {w W : ℕ} (h : w ≤ W) : (2 : ℚ) ^ w ≤ 2 ^ W :=
  pow_le_pow_right₀ (by norm_num) h

/-- `PlateauOK` on a finite plateau from bounds on `ω₅`. -/
lemma plateauOK_of {n nref : ℕ} {w W : ℕ} (hn : nref ≤ n)
    (hw : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a ≤ n → b ≤ n → omega5 (a * b) ≤ w)
    (hW : ∀ a : ℕ, a ≠ 0 → a ≤ n → omega5 a ≤ W) :
    PlateauOK n nref (2 ^ w) (2 ^ max 5 W + 2) := by
  have hn' : (nref : ℚ) ≤ n := by exact_mod_cast hn
  constructor
  · intro a b ha hb han hbn
    have := pow_le_of (hw a b ha hb han hbn)
    have h0 : (0:ℚ) ≤ 2 ^ omega5 (a * b) := by positivity
    nlinarith
  · intro a ha han
    have h1 : max 5 (omega5 a) ≤ max 5 W := max_le_max (le_refl 5) (hW a ha han)
    have := pow_le_of h1
    have h0 : (0:ℚ) ≤ 2 ^ max 5 (omega5 a) + 2 := by positivity
    nlinarith

/-- The tail plateau of `PlateauCover` (`n ≥ 7,159,295`, `e* = 2048`, `THR* = 66`). -/
def PlateauTail : Prop := ∀ n : ℕ, 7159295 ≤ n → PlateauOK n 7159295 2048 66

/-- **Finite plateaus proved**: `PlateauCover` follows from its tail and from the atom bounds
(`ZBoundAt`) on the two ranges. -/
theorem plateauCover_of (hT : PlateauTail)
    (hZ : ∀ n, n0 ≤ n → n ≤ 7159294 → ZBoundAt n K1.eps (K1.tail / 24))
    (hZt : ∀ n, 7159295 ≤ n → ZBoundAt n Ktail.eps (Ktail.tail / 24)) : PlateauCover := by
  intro n hn
  have hn' := hn
  unfold n0 at hn
  by_cases h1 : n ≤ 187890
  · refine ⟨(K1, 81578, 256, 34), by simp [plateaus], hn, ?_, hZ n hn' (by omega)⟩
    have := plateauOK_of (n := n) (nref := 81578) (w := 8) (W := 5) hn
      (fun a b ha hb han hbn => by
        have := omega_pair_le (by decide) not_split_187890 h1 a b ha hb han hbn; omega)
      (fun a ha han => omega_one_le5 (by omega) a ha han)
    norm_num at this ⊢; exact this
  by_cases h2 : n ≤ 1113958
  · refine ⟨(K1, 187891, 512, 34), by simp [plateaus], (by show 187891 ≤ n; omega), ?_,
      hZ n hn' (by omega)⟩
    have := plateauOK_of (n := n) (nref := 187891) (w := 9) (W := 5) (by omega)
      (fun a b ha hb han hbn => by
        have := omega_pair_le (by decide) not_split_1113958 h2 a b ha hb han hbn; omega)
      (fun a ha han => omega_one_le5 (by omega) a ha han)
    norm_num at this ⊢; exact this
  by_cases h3 : n ≤ 1616614
  · refine ⟨(K1, 1113959, 1024, 34), by simp [plateaus], (by show 1113959 ≤ n; omega), ?_,
      hZ n hn' (by omega)⟩
    have := plateauOK_of (n := n) (nref := 1113959) (w := 10) (W := 5) (by omega)
      (fun a b ha hb han hbn => by
        have := omega_pair_le (by decide) not_split_7159294 (by omega : n ≤ 7159294)
          a b ha hb han hbn; omega)
      (fun a ha han => omega_one_le5 (by omega) a ha han)
    norm_num at this ⊢; exact this
  by_cases h4 : n ≤ 7159294
  · refine ⟨(K1, 1616615, 1024, 66), by simp [plateaus], (by show 1616615 ≤ n; omega), ?_,
      hZ n hn' h4⟩
    have := plateauOK_of (n := n) (nref := 1616615) (w := 10) (W := 6) (by omega)
      (fun a b ha hb han hbn => by
        have := omega_pair_le (by decide) not_split_7159294 h4 a b ha hb han hbn; omega)
      (fun a ha han => omega_one_le6 (by omega) a ha han)
    norm_num at this ⊢; exact this
  · exact ⟨(Ktail, 7159295, 2048, 66), by simp [plateaus], (by show 7159295 ≤ n; omega),
      hT n (by omega), hZt n (by omega)⟩

end Erdos883.Asym
