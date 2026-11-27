import Erdos883.AsymBoxT6

/-!
# BoxSound tail (G4), part T7: **`BoxTailTU` proved**

Split of the real instance (kept set `A'`, `k' = |U_{A'}|`, `T' = |T_{A'}|`, `m + 1 ≤ k' + T'`,
`J = ⌊j q⌋`, `T_f = ⌊t q⌋`):
* `m ≤ 3` : shape F alone (`coreTU_TF`);
* `m + 1 ≤ min(k', J+2) + min(T', T_f+1)` : shape B + F, no insertion (`coreTU_BF`);
* units short (`k' < J + 2`) : core `(T_f + 1, k')`, `s = m - k' - T_f` extra `T`-vertices after
  `τ_def` (`insTU_T`); then `κ_lo ≤ j` by the grid, the tight rule gives `1/2 - d_E ≥ 1/5`,
  `s ≤ |X|`;
* `T` short (`T' < T_f + 1`) : core `(T', J + 2)`, `s = m - J - 1 - T'` extra units after `w 0`
  (`insTU_U`); then `t = 1 - ρ_hi` by the grid, the second tight rule gives `3/4 - d ≥ 1/5`,
  `s ≤ |X|`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

lemma hdd_eq {d : ℚ} (hd0 : 0 ≤ d) (hd3 : d ≤ 3) : min d 2 + min (d - min d 2) 1 = d := by
  rcases le_total d 2 with h | h
  · rw [min_eq_left h, sub_self, min_eq_left (by norm_num : (0 : ℚ) ≤ 1)]; ring
  · rw [min_eq_right h, min_eq_left (by linarith)]; ring

set_option maxHeartbeats 8000000 in
/-- **Core statement TU, proved.** -/
theorem boxTailTU_holds : BoxTailTU := by
  intro I THR mdl n A kl rh d H M hM12 j t hjM htM ht1 hjkl hj240 hjz htight htz htight2 m hm2
    hmq hbud x hx hsur o nd hnd hside hslack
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
  have hkAk : kA (Ak n A) = k' := rfl
  have hkA : kA A = (A.filter IsU).card := rfl
  have hbud' : m + 1 ≤ k' + T' := by rw [hkA] at hbud; omega
  -- real sizes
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
  have hk'3 : 3 ≤ k' := by
    have : (3 : ℚ) ≤ k' := by linarith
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
    obtain ⟨S, hSt, _, hS⟩ := coreTU_TF H hM12 hjM htM hx hsur o hslack (mc := m) hm2
      (by omega) (by have : (m : ℚ) ≤ 3 := by exact_mod_cast hsmall
                     show (m : ℚ) ≤ t * q + 1
                     linarith)
    refine supTU_noins H S (t := t) ?_ hnd hside hS
    rw [hSt]
    have : (m : ℚ) ≤ 3 := by exact_mod_cast hsmall
    show (m : ℚ) ≤ t * q + 1
    linarith
  push Not at hsmall
  by_cases hfit : m + 1 ≤ min k' (J + 2) + min T' (Tf + 1)
  · ------------------------------------------------------------------ no insertion
    set jr := min (min k' (J + 2)) (m - 1) with hjr
    set tr := m + 1 - jr with htr
    have hjr3 : 3 ≤ jr := by omega
    have htrT : tr ≤ T' := by omega
    have htrf : tr ≤ Tf + 1 := by omega
    have htrq : (tr : ℚ) ≤ t * q + 1 := by
      have : (tr : ℚ) ≤ Tf + 1 := by exact_mod_cast htrf
      linarith
    have hjrq : ((jr - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : jr - 1 ≤ J + 1 := by omega
      have : ((jr - 1 : ℕ) : ℚ) ≤ J + 1 := by exact_mod_cast this
      linarith
    obtain ⟨S, hSt, _, hS⟩ := coreTU_BF H hM12 hjM htM hx hsur o hslack (mc := m) (tr := tr)
      (jr := jr) (by omega) (by omega) hjr3 (by omega) htrT htrq hjrq
    exact supTU_noins H S (t := t) (by rw [hSt]; exact htrq) hnd hside hS
  push Not at hfit
  rcases le_or_gt (J + 2) k' with hJk | hkJ
  · ------------------------------------------------------------------ `T` short
    have hT'lt : T' < Tf + 1 := by
      by_contra hc; push Not at hc
      rw [min_eq_right hJk, min_eq_right hc] at hfit; omega
    set mc := J + 1 + T' with hmc
    obtain ⟨s, rfl⟩ : ∃ s, m = mc + s := ⟨m - mc, by
      rw [min_eq_right hJk, min_eq_left hT'lt.le] at hfit; omega⟩
    have hs1 : 1 ≤ s := by rw [min_eq_right hJk, min_eq_left hT'lt.le] at hfit; omega
    have htrq : (T' : ℚ) ≤ t * q + 1 := by
      have : (T' : ℚ) ≤ Tf := by exact_mod_cast (show T' ≤ Tf by omega)
      linarith
    have hjrq : ((J + 2 - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      rw [show J + 2 - 1 = J + 1 by omega]; push_cast; linarith
    obtain ⟨S, hSt, hSj, hcore⟩ := coreTU_BF H hM12 hjM htM hx hsur o hslack (mc := mc) (tr := T')
      (jr := J + 2) (by omega) (by omega) (by omega) hJk le_rfl htrq hjrq
    -- the extra units
    set V := (Ak n A).filter IsU with hV
    set B := (range S.j).image S.w with hB
    have hs : s ≤ (V \ B).card := by
      have h1 : V.card - B.card ≤ (V \ B).card := card_sdiff_ge' V B
      have h2 : B.card ≤ S.j := card_image_range_le S.w S.j
      have : V.card = k' := rfl
      omega
    obtain ⟨xx, hxm, hxinj⟩ := extras hs
    have hxA : ∀ i < s, xx i ∈ Ak n A := fun i hi => (mem_filter.1 (hxm i hi).1).1
    have hxU : ∀ i < s, IsU (xx i) := fun i hi => (mem_filter.1 (hxm i hi).1).2
    have hdis : ∀ i < s, ∀ i' < S.j, xx i ≠ S.w i' := fun i hi i' hi' h =>
      (hxm i hi).2 (h ▸ mem_image_of_mem S.w (mem_range.2 hi'))
    have hj2 : 2 ≤ S.j := by rw [hSj]; omega
    set R := insTU_U S hj2 s xx hxA hxU hxinj hdis with hR
    have hRt : R.t = S.t := rfl
    -- the grid: `t = 1 - ρ_hi`
    have hT'u : (T' : ℚ) + 1 < t * q := by
      have h1 : ((mc + s : ℕ) : ℚ) ≤ j * q + t * q := hmq'
      have h2 : ((J : ℚ) + 1 + T' + 1) ≤ ((mc + s : ℕ) : ℚ) := by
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
    refine supTU_ins H R (t := t) (sb := 0) (by rw [hRt, hSt]; push_cast; show (T' : ℚ) ≤ t * q + 1 + 0; linarith) hnd hside
      hcore (p := S.t) rfl (by rw [hSt]; omega) (insTU_U_b S hj2 s xx _ _ _ _)
      (fun k _ => Iff.rfl) (fun k hk => by rw [hRt]; constructor <;> intro h <;> omega)
      (fun k _ hk1 _ => ?_) (by omega)
    have := lamZ_L_ge (dd := d) (rh := rh) (t := t) (b := bTU R.t R.τ R.w) (tE := R.t) (k := k)
      (by rw [hRt]; omega)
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
    have hjrq : ((k' - 1 : ℕ) : ℚ) ≤ j * q + 1 := by
      have : k' - 1 ≤ J := by omega
      have : ((k' - 1 : ℕ) : ℚ) ≤ J := by exact_mod_cast this
      linarith
    obtain ⟨S, hSt, hSj, hcore⟩ := coreTU_BF H hM12 hjM htM hx hsur o hslack (mc := mc)
      (tr := Tf + 1) (jr := k') (by omega) (by omega) hk'3 le_rfl hTf htrq hjrq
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
    set R := insTU_T S s xx hxA hxT hxinj hdis with hR
    have hRt : R.t = S.t + s := rfl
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
    refine supTU_ins H R (t := t) (sb := s) (by rw [hRt, hSt]; push_cast; show (Tf : ℚ) + 1 + s ≤ t * q + 1 + s; linarith) hnd hside
      hcore (p := 0) rfl (by omega) (insTU_T_b S s xx _ _ _ _)
      (fun k hk => (Nat.not_lt_zero k hk).elim) (fun k hk => by rw [hRt]; constructor <;> intro h <;> omega)
      (fun k _ _ hk2 => ?_) (by omega)
    have := lamZ_E_ge (dd := d) (rh := rh) (t := t) (b := bTU R.t R.τ R.w) (tE := R.t) (k := k)
      (by rw [hRt, hSt]; omega)
    linarith

end Erdos883.AsymBoxG
