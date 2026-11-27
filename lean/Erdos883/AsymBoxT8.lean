import Erdos883.AsymBoxT7

/-!
# BoxSound tail (G4), part T8: **`BoxTailUU` and `BoxTailUU0` proved**

UU (`t > 0`): as TU, with `j_r = min(k', J + 3, m)`, shape F alone for `m ≤ 3`; units short →
`insUU_T` (extra `T`-vertices after `u'`), `T` short → `insUU_U` (extra units after `w 0`).
UU0 (`t = 0`): `m + 1 ≤ k'` → `uu0Strat`; otherwise the core `uu0Strat` on `m_c = k' - 1` with
`s = m + 1 - k'` extra `T`-vertices after `u'` (the generalised `uu1Strat`), tight rule by the grid.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

set_option maxHeartbeats 8000000 in
/-- **Core statement UU, proved.** -/
theorem boxTailUU_holds : BoxTailUU := by
  intro I THR mdl n A kl rh d H M hM12 j t hjM htM ht1 hjkl hj240 hjz htight htz htight2 m hm2
    hmq hbud y hy hsur o nd hnd hside hslack
  classical
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hq := H.hq
  have hqb := H.hqbig
  have hcRq := H.hcRq
  have hu := H.hu0
  have hqu := H.hqu
  have hcR0 : (0 : ℚ) ≤ cR * n := by unfold cR; positivity
  have hUT := card_UT_Ak n A
  have hkU := card_filter_Ak n A IsU
  have hkT := card_filter_Ak n A IsT
  have hXD : (Xbad n (Dd n A) A).card ≤ Dd n A := Xbad_card_le_D H.hA
  have hXc : ((Xbad n (Dd n A) A).card : ℚ) ≤ cR * n := Xbad_card_le_cR H.hA
  set X := Xbad n (Dd n A) A with hXdef
  have hk'le := card_filter_Ak_le n A IsU
  have hT'le := card_filter_Ak_le n A IsT
  set k' := ((Ak n A).filter IsU).card with hk'def
  set T' := ((Ak n A).filter IsT).card with hT'def
  have hkA : kA A = (A.filter IsU).card := rfl
  have hkAk : kA (Ak n A) = k' := rfl
  have hbud' : m + 1 ≤ k' + T' := by rw [hkA] at hbud; omega
  have hkq : kl * q ≤ (A.filter IsU).card := H.hkl
  have hTA : (1 - rh) * q - 1 / 3 ≤ ((A.filter IsT).card : ℚ) := H.hTA
  have hkU' : ((A.filter IsU).card : ℚ) ≤ k' + X.card := by exact_mod_cast hkU
  have hkT' : ((A.filter IsT).card : ℚ) ≤ T' + X.card := by exact_mod_cast hkT
  have hMu : (14 : ℚ) * I.u1 ≤ ((M : ℚ) + 2) * I.u1 := by
    have : (12 : ℚ) ≤ M := by exact_mod_cast hM12
    nlinarith
  have htq14 : (14 : ℚ) ≤ t * q := by
    have h1 : 14 * I.u1 * q ≤ t * q := mul_le_mul_of_nonneg_right (hMu.trans htM) hq.le
    nlinarith
  have h1rh : 1 / 20 ≤ 1 - rh := by
    obtain ⟨z, hz⟩ := H.hrh20
    have ht0 : 0 < t := by nlinarith
    have : (z : ℚ) < 20 := by rw [← hz]; linarith
    have : z ≤ 19 := by have : z < 20 := by exact_mod_cast this
                        omega
    have : (z : ℚ) ≤ 19 := by exact_mod_cast this
    linarith
  have hk'q : q / 20 - cR * n ≤ (k' : ℚ) := by
    have := H.hkl0; nlinarith
  have hT'q : q / 20 - 1 / 3 - cR * n ≤ (T' : ℚ) := by nlinarith
  have hk'4 : 4 ≤ k' := by
    have : (4 : ℚ) ≤ k' := by linarith
    exact_mod_cast this
  have hT'4 : 4 ≤ T' := by
    have : (4 : ℚ) ≤ T' := by linarith
    exact_mod_cast this
  obtain ⟨J, hJ1, hJ2⟩ := nat_floor_exists (j * q) (by positivity)
  obtain ⟨Tf, hT1, hT2⟩ := nat_floor_exists (t * q) (by positivity)
  have hjq : q / 240 ≤ j * q := by nlinarith
  have hJ1' : 1 ≤ J := by
    have : (0 : ℚ) < J := by linarith
    exact_mod_cast this
  have hTf1 : 1 ≤ Tf := by
    have : (0 : ℚ) < Tf := by linarith
    exact_mod_cast this
  have hmq' : (m : ℚ) ≤ j * q + t * q := by rw [← add_mul]; exact hmq
  have hm_lt : m + 1 ≤ J + Tf + 2 := by
    have : (m : ℚ) < J + Tf + 2 := by linarith
    have : m < J + Tf + 2 := by exact_mod_cast this
    omega
  by_cases hsmall : m ≤ 3
  · ------------------------------------------------------------------ shape F alone
    have hm3 : ((m - 1 : ℕ) : ℚ) ≤ 3 := by exact_mod_cast (show m - 1 ≤ 3 by omega)
    obtain ⟨S, hSt, _, hS⟩ := coreUU_TF H hM12 hjM htM hy hsur o hslack (mc := m) hm2
      (by omega) (by show ((m - 1 : ℕ) : ℚ) ≤ t * q + 1; linarith)
    refine supUU_noins H S (t := t) ?_ hnd hside hS
    rw [hSt]
    show ((m - 1 : ℕ) : ℚ) ≤ t * q + 1
    linarith
  push Not at hsmall
  by_cases hfit : m + 1 ≤ min k' (J + 3) + min T' (Tf + 1)
  · ------------------------------------------------------------------ no insertion
    set jr := min (min k' (J + 3)) m with hjr
    set tr := m + 1 - jr with htr
    have htrf : tr ≤ Tf + 1 := by omega
    have htrq : (tr : ℚ) ≤ t * q + 1 := by
      have : (tr : ℚ) ≤ Tf + 1 := by exact_mod_cast htrf
      linarith
    have hjrq : ((jr - 1 - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : jr - 1 - 1 ≤ J + 1 := by omega
      have : ((jr - 1 - 1 : ℕ) : ℚ) ≤ J + 1 := by exact_mod_cast this
      linarith
    obtain ⟨S, hSt, _, hS⟩ := coreUU_BF H hM12 hjM htM hy hsur o hslack (mc := m) (t' := tr)
      (jr := jr) (by omega) (by omega) (by omega) (by omega) (by omega) htrq hjrq
    exact supUU_noins H S (t := t) (by rw [hSt]; exact htrq) hnd hside hS
  push Not at hfit
  rcases le_or_gt (J + 3) k' with hJk | hkJ
  · ------------------------------------------------------------------ `T` short
    have hT'lt : T' < Tf + 1 := by
      by_contra hc; push Not at hc
      rw [min_eq_right hJk, min_eq_right hc] at hfit; omega
    set mc := J + 2 + T' with hmc
    obtain ⟨s, rfl⟩ : ∃ s, m = mc + s := ⟨m - mc, by
      rw [min_eq_right hJk, min_eq_left hT'lt.le] at hfit; omega⟩
    have hs1 : 1 ≤ s := by rw [min_eq_right hJk, min_eq_left hT'lt.le] at hfit; omega
    have htrq : (T' : ℚ) ≤ t * q + 1 := by
      have : (T' : ℚ) ≤ Tf := by exact_mod_cast (show T' ≤ Tf by omega)
      linarith
    have hjrq : ((J + 3 - 1 - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      rw [show J + 3 - 1 - 1 = J + 1 by omega]; push_cast; linarith
    obtain ⟨S, hSt, hSj, hcore⟩ := coreUU_BF H hM12 hjM htM hy hsur o hslack (mc := mc)
      (t' := T') (jr := J + 3) (by omega) (by omega) (by omega) hJk le_rfl htrq hjrq
    -- the extra units
    set V := (Ak n A).filter IsU with hV
    set B := insert S.u' ((range (S.j - 1)).image S.w) with hB
    have hs : s ≤ (V \ B).card := by
      have h1 : V.card - B.card ≤ (V \ B).card := card_sdiff_ge' V B
      have h2 : ((range (S.j - 1)).image S.w).card ≤ S.j - 1 := card_image_range_le S.w (S.j - 1)
      have h3 : B.card ≤ ((range (S.j - 1)).image S.w).card + 1 :=
        card_insert_le S.u' ((range (S.j - 1)).image S.w)
      have : V.card = k' := rfl
      omega
    obtain ⟨xx, hxm, hxinj⟩ := extras hs
    have hxA : ∀ i < s, xx i ∈ Ak n A := fun i hi => (mem_filter.1 (hxm i hi).1).1
    have hxU : ∀ i < s, IsU (xx i) := fun i hi => (mem_filter.1 (hxm i hi).1).2
    have hdis : ∀ i < s, ∀ i' < S.j - 1, xx i ≠ S.w i' := fun i hi i' hi' h =>
      (hxm i hi).2 (h ▸ mem_insert_of_mem (mem_image_of_mem S.w (mem_range.2 hi')))
    have hxu : ∀ i < s, xx i ≠ S.u' := fun i hi h => (hxm i hi).2 (h ▸ mem_insert_self _ _)
    have hj3 : 3 ≤ S.j := by rw [hSj]; omega
    set R := insUU_U S hj3 s xx hxA hxU hxinj hdis hxu with hR
    have hRt : R.t = S.t := rfl
    have huE : uuE S.t = T' + 1 := by rw [hSt]; unfold uuE; rw [if_neg (by omega)]
    -- the grid: `t = 1 - ρ_hi`
    have hT'u : (T' : ℚ) + 1 < t * q := by
      have h1 : ((mc + s : ℕ) : ℚ) ≤ j * q + t * q := hmq'
      have h2 : ((J : ℚ) + 2 + T' + 1) ≤ ((mc + s : ℕ) : ℚ) := by
        rw [hmc]; push_cast
        have : (1 : ℚ) ≤ s := by exact_mod_cast hs1
        linarith
      linarith
    have ht1rh : 1 - rh ≤ t := by
      refine grid_le (grid_one_sub H.hrh20) htz ?_
      by_contra hc; push Not at hc
      have : q / 240 ≤ (1 - rh - t) * q := by nlinarith
      nlinarith
    have hd2 := htight2 (by nlinarith) (by linarith)
    have hd2' := hdd_eq H.hd0 H.hd3
    have hsX : s ≤ X.card := by
      have : (s : ℚ) < X.card + 1 := by
        have h1 : ((mc + s : ℕ) : ℚ) ≤ j * q + t * q := hmq'
        rw [hmc] at h1; push_cast at h1
        nlinarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hXX : X.card = (Xbad n (Dd n A) A).card := rfl
    refine supUU_ins H R (t := t) (sb := 0)
      (by rw [hRt, hSt]; push_cast; show (T' : ℚ) ≤ t * q + 1 + 0; linarith) hnd hside
      hcore (p := S.t + 1) rfl (by rw [hSt]; omega) (insUU_U_b S hj3 s xx _ _ _ _ _)
      (fun k _ => Iff.rfl) (fun k hk => by rw [hRt, huE]; rw [hSt] at hk; constructor <;> intro h <;> omega)
      (fun k _ hk1 _ => ?_) (by omega)
    have := lamZ_L_ge (dd := d) (rh := rh) (t := t) (b := bUU R.t R.u' R.τ R.w) (tE := uuE R.t)
      (k := k) (by rw [hRt, huE]; rw [hSt] at hk1; omega)
    linarith
  · ------------------------------------------------------------------ units short
    have hTf : Tf + 1 ≤ T' := by
      by_contra hc; push Not at hc
      rw [min_eq_left hkJ.le, min_eq_left hc.le] at hfit; omega
    set mc := k' + Tf with hmc
    obtain ⟨s, rfl⟩ : ∃ s, m = mc + s := ⟨m - mc, by
      rw [min_eq_left hkJ.le, min_eq_right hTf] at hfit; omega⟩
    have hs1 : 1 ≤ s := by rw [min_eq_left hkJ.le, min_eq_right hTf] at hfit; omega
    have htrq : ((Tf + 1 : ℕ) : ℚ) ≤ t * q + 1 := by push_cast; linarith
    have hjrq : ((k' - 1 - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : k' - 1 - 1 ≤ J := by omega
      have : ((k' - 1 - 1 : ℕ) : ℚ) ≤ J := by exact_mod_cast this
      linarith
    obtain ⟨S, hSt, hSj, hcore⟩ := coreUU_BF H hM12 hjM htM hy hsur o hslack (mc := mc)
      (t' := Tf + 1) (jr := k') (by omega) (by omega) hk'4 le_rfl hTf htrq hjrq
    -- the extra `T`-vertices
    set V := (Ak n A).filter IsT with hV
    set B := block S.t S.τ with hB
    have hs : s ≤ (V \ B).card := by
      have h1 : V.card - B.card ≤ (V \ B).card := card_sdiff_ge' V B
      have h2 : B.card ≤ S.t := card_block_le S.t S.τ
      have : V.card = T' := rfl
      omega
    obtain ⟨xx, hxm, hxinj⟩ := extras hs
    have hxA : ∀ i < s, xx i ∈ Ak n A := fun i hi => (mem_filter.1 (hxm i hi).1).1
    have hxT : ∀ i < s, IsT (xx i) := fun i hi => (mem_filter.1 (hxm i hi).1).2
    have hdis : ∀ i < s, ∀ i' < S.t, xx i ≠ S.τ i' := fun i hi i' hi' h =>
      (hxm i hi).2 (h ▸ mem_image_of_mem S.τ (mem_range.2 hi'))
    set R := insUU_T S s xx hxA hxT hxinj hdis with hR
    have hRt : R.t = s + S.t := rfl
    have huE : uuE R.t = s + (Tf + 1) + 1 := by rw [hRt, hSt]; unfold uuE; rw [if_neg (by omega)]
    have huE0 : uuE S.t = Tf + 1 + 1 := by rw [hSt]; unfold uuE; rw [if_neg (by omega)]
    -- the grid: `κ_lo ≤ j`
    have hk'j : (k' : ℚ) < j * q := by
      have h1 : ((mc + s : ℕ) : ℚ) ≤ j * q + t * q := hmq'
      rw [hmc] at h1; push_cast at h1
      have : (1 : ℚ) ≤ s := by exact_mod_cast hs1
      linarith
    have hklj : kl ≤ j := by
      refine grid_le (grid20 H.hkl20) hjz ?_
      by_contra hc; push Not at hc
      have : q / 240 ≤ (kl - j) * q := by nlinarith
      nlinarith
    have hd1 := htight (by linarith)
    have hsX : s ≤ X.card := by
      have : (s : ℚ) < X.card + 1 := by
        have h1 : ((mc + s : ℕ) : ℚ) ≤ j * q + t * q := hmq'
        rw [hmc] at h1; push_cast at h1
        have : j * q ≤ kl * q := mul_le_mul_of_nonneg_right hjkl hq.le
        nlinarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hXX : X.card = (Xbad n (Dd n A) A).card := rfl
    refine supUU_ins H R (t := t) (sb := s)
      (by rw [hRt, hSt]; push_cast; show (s : ℚ) + (Tf + 1) ≤ t * q + 1 + s; linarith) hnd hside
      hcore (p := 0) rfl (by omega) (insUU_T_b S s xx _ _ _ _)
      (fun k hk => (Nat.not_lt_zero k hk).elim)
      (fun k hk => by rw [huE, huE0]; constructor <;> intro h <;> omega)
      (fun k _ _ hk2 => ?_) (by omega)
    have := lamZ_E_ge (dd := d) (rh := rh) (t := t) (b := bUU R.t R.u' R.τ R.w) (tE := uuE R.t)
      (k := k) (by rw [huE]; omega)
    linarith

set_option maxHeartbeats 8000000 in
/-- **Core statement UU0, proved.** -/
theorem boxTailUU0_holds : BoxTailUU0 := by
  intro I THR mdl n A kl rh d H M hM2 j hjM hjkl hj240 hjz htight m hm2 hmq hbud y hy hsur nd hnd
    hside hslack
  classical
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hq := H.hq
  have hqb := H.hqbig
  have hcRq := H.hcRq
  have hu := H.hu0
  have hcR0 : (0 : ℚ) ≤ cR * n := by unfold cR; positivity
  have hUT := card_UT_Ak n A
  have hkU := card_filter_Ak n A IsU
  have hXc : ((Xbad n (Dd n A) A).card : ℚ) ≤ cR * n := Xbad_card_le_cR H.hA
  have hXD : (Xbad n (Dd n A) A).card ≤ Dd n A := Xbad_card_le_D H.hA
  set X := Xbad n (Dd n A) A with hXdef
  set k' := ((Ak n A).filter IsU).card with hk'def
  set T' := ((Ak n A).filter IsT).card with hT'def
  have hkA : kA A = (A.filter IsU).card := rfl
  have hkAk : kA (Ak n A) = k' := rfl
  have hbud' : m + 1 ≤ k' + T' := by rw [hkA] at hbud; omega
  have hkq : kl * q ≤ (A.filter IsU).card := H.hkl
  have hkU' : ((A.filter IsU).card : ℚ) ≤ k' + X.card := by exact_mod_cast hkU
  have hk'q : q / 20 - cR * n ≤ (k' : ℚ) := by
    have := H.hkl0; nlinarith
  have hk'4 : 4 ≤ k' := by
    have : (4 : ℚ) ≤ k' := by linarith
    exact_mod_cast this
  have hmk : (m : ℚ) ≤ (A.filter IsU).card := by
    have : j * q ≤ kl * q := mul_le_mul_of_nonneg_right hjkl hq.le
    linarith
  have hNB : ∀ mc : ℕ, mc ≤ m → ((mc - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
    intro mc hmc
    have : ((mc - 1 : ℕ) : ℚ) ≤ m := by exact_mod_cast (show mc - 1 ≤ m by omega)
    linarith
  by_cases hcase : m + 1 ≤ k'
  · ------------------------------------------------------------------ `uu0Strat`
    obtain ⟨S, hSt, _, hS⟩ := coreUU0 H hM2 hjM hy hsur hslack (mc := m) hm2 hcase
      (hNB m le_rfl)
    refine supUU_noins H S (t := 0) ?_ hnd hside hS
    rw [hSt]; norm_num
  · ------------------------------------------------------------------ units short: insert `T`s
    push Not at hcase
    set mc := k' - 1 with hmc
    obtain ⟨s, rfl⟩ : ∃ s, m = mc + s := ⟨m - mc, by omega⟩
    have hs1 : 1 ≤ s := by omega
    obtain ⟨S, hSt, hSj, hcore⟩ := coreUU0 H hM2 hjM hy hsur hslack (mc := mc) (by omega)
      (by omega) (hNB mc (by omega))
    set V := (Ak n A).filter IsT with hV
    set B := block S.t S.τ with hB
    have hs : s ≤ (V \ B).card := by
      have h1 : V.card - B.card ≤ (V \ B).card := card_sdiff_ge' V B
      have h2 : B.card ≤ S.t := card_block_le S.t S.τ
      have : V.card = T' := rfl
      omega
    obtain ⟨xx, hxm, hxinj⟩ := extras hs
    have hxA : ∀ i < s, xx i ∈ Ak n A := fun i hi => (mem_filter.1 (hxm i hi).1).1
    have hxT : ∀ i < s, IsT (xx i) := fun i hi => (mem_filter.1 (hxm i hi).1).2
    have hdis : ∀ i < s, ∀ i' < S.t, xx i ≠ S.τ i' := fun i hi i' hi' h =>
      (hxm i hi).2 (h ▸ mem_image_of_mem S.τ (mem_range.2 hi'))
    set R := insUU_T S s xx hxA hxT hxinj hdis with hR
    have hRt : R.t = s + S.t := rfl
    have huE : uuE R.t = s + 1 := by rw [hRt, hSt]; unfold uuE; rw [if_neg (by omega)]
    have huE0 : uuE S.t = 0 := by rw [hSt]; rfl
    -- the grid: `κ_lo ≤ j`
    have hk'j : (k' : ℚ) ≤ j * q := by
      have h1 : ((mc + s : ℕ) : ℚ) ≤ j * q := hmq
      have : k' ≤ mc + s := by omega
      have : (k' : ℚ) ≤ ((mc + s : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    have hklj : kl ≤ j := by
      refine grid_le (grid20 H.hkl20) hjz ?_
      by_contra hc; push Not at hc
      have : q / 240 ≤ (kl - j) * q := by nlinarith
      nlinarith
    have hd1 := htight (by linarith)
    have hsX : s ≤ X.card + 1 := by
      have : ((mc + s : ℕ) : ℚ) ≤ X.card + k' := by linarith
      have : mc + s ≤ X.card + k' := by exact_mod_cast this
      omega
    have hXX : X.card = (Xbad n (Dd n A) A).card := rfl
    refine supUU_ins H R (t := 0) (sb := s)
      (by rw [hRt, hSt]; push_cast; linarith) hnd hside
      hcore (p := 0) rfl (by omega) (insUU_T_b S s xx _ _ _ _)
      (fun k hk => (Nat.not_lt_zero k hk).elim)
      (fun k hk => by rw [huE, huE0]; constructor <;> intro h <;> omega)
      (fun k _ _ hk2 => ?_) (by omega)
    have := lamZ_E_ge (dd := d) (rh := rh) (t := 0) (b := bUU R.t R.u' R.τ R.w) (tE := uuE R.t)
      (k := k) (by rw [huE]; omega)
    linarith

end Erdos883.AsymBoxG
