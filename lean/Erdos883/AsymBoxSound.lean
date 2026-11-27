import Erdos883.AsymBoxC6

/-!
# BoxSound (G3), assembly below `P7`: **`BoxSound` for `n < P7`**

For a plateau `(K, nref, e, thr)` and `nref ≤ n < P7` with `PlateauOK n nref e thr`:
* the interval `I = ⟨nref, n, E(n), W(n)⟩` (`E(n) = max 2^{ω₅(ab)}`, `W(n) = max ω₅(a)` over
  `[1,n]`) satisfies `IvConstsOK I`, and `I.u₁ = 6/nref` is the certificate's `u`;
* P1's model `mdlB` is `ModelValid I` (`AsymBoxModel`);
* `Box.buildExplicit` is `Mid.buildExplicit` with the model `mdlB` (`build_eq`);
* `slackPv K b u e ≥ 0` gives `slackPv K0 b u 0 ≥ e·u =: nd` and PlateauOK(1) gives
  `E(n) ≤ q·nd` (the Uniform Lemma in product form);
* PlateauOK(2) gives the existence threshold `THR = thr·u` for `ω₅ ≤ W(n)`;
* the tight-option side condition `E(n) + 24 ≤ q/5` follows from `30(e + 24) ≤ nref`;
then F6's box cores (generalised, `AsymBoxC3`–`C6`) give `Supplies A m`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound

/-! ## Interval constants at `n` -/

/-- `E(n) = max_{a,b ∈ [1,n]} 2^{ω₅(ab)}`. -/
def eMax (n : ℕ) : ℕ := ((Icc 1 n) ×ˢ (Icc 1 n)).sup (fun p => 2 ^ omega5 (p.1 * p.2))

/-- `W(n) = max_{a ∈ [1,n]} ω₅(a)`. -/
def wMax (n : ℕ) : ℕ := (Icc 1 n).sup omega5

/-- The interval `[nref, n]` with the constants of `n`. -/
def ivAt (nref n : ℕ) : Iv := ⟨nref, n, eMax n, wMax n⟩

lemma ivAt_ok (nref n : ℕ) : IvConstsOK (ivAt nref n) := by
  refine ⟨fun a b ha hb han hbn => ?_, fun a ha han => ?_⟩
  · change a ≤ n at han
    change b ≤ n at hbn
    show 2 ^ omega5 (a * b) ≤ eMax n
    have hmem : (a, b) ∈ (Icc 1 n) ×ˢ (Icc 1 n) :=
      mem_product.2 ⟨mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 ha, han⟩,
        mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hb, hbn⟩⟩
    exact le_sup (f := fun p : ℕ × ℕ => 2 ^ omega5 (p.1 * p.2)) hmem
  · change a ≤ n at han
    show omega5 a ≤ wMax n
    exact le_sup (f := omega5) (mem_Icc.2 ⟨by omega, han⟩)

lemma eMax_le {n nref : ℕ} {e thr : ℚ} (hP : PlateauOK n nref e thr) (hn : 1 ≤ n) :
    (eMax n : ℚ) * nref ≤ e * n := by
  have hne : ((Icc 1 n) ×ˢ (Icc 1 n)).Nonempty := ⟨(1, 1), mem_product.2 ⟨mem_Icc.2 ⟨le_rfl, hn⟩,
    mem_Icc.2 ⟨le_rfl, hn⟩⟩⟩
  obtain ⟨p, hp, hpe⟩ := exists_mem_eq_sup _ hne (fun p : ℕ × ℕ => 2 ^ omega5 (p.1 * p.2))
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  have := hP.1 p.1 p.2 (by have := (mem_Icc.1 h1).1; omega) (by have := (mem_Icc.1 h2).1; omega)
    (mem_Icc.1 h1).2 (mem_Icc.1 h2).2
  unfold eMax; rw [hpe]; push_cast; exact this

lemma wMax_thr {n nref : ℕ} {e thr : ℚ} (hP : PlateauOK n nref e thr) (hn : 1 ≤ n) :
    ((2 : ℚ) ^ max 5 (wMax n) + 2) * nref ≤ thr * n := by
  have hne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hn⟩⟩
  obtain ⟨a, ha, hae⟩ := exists_mem_eq_sup _ hne omega5
  have := hP.2 a (by have := (mem_Icc.1 ha).1; omega) (mem_Icc.1 ha).2
  unfold wMax; rw [hae]; exact this

/-! ## `Box.buildExplicit` is `Mid.buildExplicit` with P1's model -/

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
theorem build_eq (c : Box.Ctx) (box : ℚ × ℚ × ℚ) (kind : Kind) (jj : ℕ) (o : Bool) :
    Box.buildExplicit c box kind jj o =
      Mid.buildExplicit ⟨mdlB c, c.u, c.M, c.THR⟩ (Box.boxpar box) kind jj o := rfl

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
theorem xy_eq (c : Box.Ctx) (u : ℚ) (M : ℕ) (THR : ℚ) (kl rh : ℚ) :
    (⟨mdlB c, u, M, THR⟩ : Mid.Ctx).xy kl rh = ((mdlB c).QU kl,
      (Xgrid.filter (fun x => decide ((mdlB c).QU kl - (mdlB c).FT x - rh > THR))).getLast?,
      (Xgrid.filter (fun y => decide (kl - (mdlB c).FU y - 2 * (1 - (mdlB c).QU kl) > THR))).getLast?) :=
  rfl

/-! ## The slack in product form -/

lemma slackPv_K0 (K : Box.Consts) (hC0 : K.C0 = 6) (hRES : K.RES = 16) (b : Built) (uw e : ℚ) :
    slackPv K b uw e = slackPv K0 b uw 0 - e * uw - K.tail := by
  unfold slackPv
  simp only [K0, hC0, hRES]
  ring

/-! ## Grid boxes -/

lemma grid_mem_boxes {ia ib ic : ℕ} (h : GridBox ia ib ic) :
    (((ia : ℚ) / 20, (ib : ℚ) / 20, (ic : ℚ) / 20) : ℚ × ℚ × ℚ) ∈ Box.boxes := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Box.boxes
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨ia - 1, by omega, ib, by omega, ic, by omega, ?_⟩
  have e : ((ia - 1 + 1 : ℕ) : ℚ) = ia := by congr 1; omega
  rw [e]
  have hb : (ib : ℚ) / 20 < min ((ia : ℚ) / 20 + Box.H) 1 := by
    unfold Box.H
    have : (ib : ℚ) ≤ ia := by exact_mod_cast h3
    have : (ib : ℚ) ≤ 19 := by exact_mod_cast h4
    apply lt_min <;> linarith
  rw [if_pos hb]

lemma not_isStrip {ia ib ic : ℕ} (h : GridBox ia ib ic) (hns : ¬ StripBox ia ib ic) :
    Box.isStrip (((ia : ℚ) / 20, (ib : ℚ) / 20, (ic : ℚ) / 20) : ℚ × ℚ × ℚ) = false := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Box.isStrip Box.boxpar Box.H
  simp only [decide_eq_false_iff_not, not_lt]
  have c1 : (1 : ℚ) ≤ ia := by exact_mod_cast h1
  have c3 : (ib : ℚ) ≤ ia := by exact_mod_cast h3
  have c5 : (ic : ℚ) ≤ 19 := by exact_mod_cast h5
  have c0 : (0 : ℚ) ≤ ic := Nat.cast_nonneg _
  have c0' : (0 : ℚ) ≤ ib := Nat.cast_nonneg _
  apply max_le
  · apply le_min <;> positivity
  · by_contra hlt
    push Not at hlt
    have hrh : min (min ((ib : ℚ) / 20 + 1 / 20) ((ia : ℚ) / 20 + 1 / 20)) 1 ≤ (ib : ℚ) / 20 + 1 / 20 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hrh1 : min (min ((ib : ℚ) / 20 + 1 / 20) ((ia : ℚ) / 20 + 1 / 20)) 1 ≤ 1 := min_le_right _ _
    rcases min_choice ((ia : ℚ) / 20) ((ic : ℚ) / 20 + 1 / 20) with hm | hm
    · rw [hm] at hlt
      have key : (ia : ℚ) + 18 < ic + ib := by linarith
      have key' : ia + 18 < ic + ib := by exact_mod_cast key
      exact hns ⟨by omega, by omega⟩
    · rw [hm] at hlt
      linarith

/-! ## Grid integrality (as in F6's B7) -/

lemma int20_div (k : ℕ) : Int20 ((k : ℚ) / 20) := int20_nat k

/-! ## The generic statement below `P7` -/

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
set_option maxHeartbeats 4000000 in
/-- **BoxSound below `P7`, generic plateau.** -/
theorem boxSound_lt_P7_gen (K : Box.Consts) (nref : ℕ) (e thr : ℚ)
    (hC0 : K.C0 = 6) (hRES : K.RES = 16) (htail : 0 ≤ K.tail) (heps : 0 ≤ K.eps)
    (hcU : 533 ≤ K.cU) (hcT : 400 ≤ K.cT) (hnref : 81578 ≤ nref) (he0 : 0 ≤ e)
    (hside0 : 30 * (e + 24) ≤ nref)
    (hcert : Box.boxCertAt K nref e thr [400, 200, 100, 50])
    (n : ℕ) (hnn : nref ≤ n) (hnP : n < P7) (hP : PlateauOK n nref e thr)
    (A : Finset ℕ) (m : ℕ) (hInst : Inst n A m) (ia ib ic : ℕ) (hGrid : GridBox ia ib ic)
    (hNS : ¬ StripBox ia ib ic) (hB : InBox n A m ia ib ic) : Supplies A m := by
  set I : Iv := ivAt nref n with hIdef
  have hIu : I.u1 = 6 / (nref : ℚ) := rfl
  have hIN1 : I.N1 = nref := rfl
  have hIN2 : I.N2 = n := rfl
  have hIe : I.e = eMax n := rfl
  have hIW : I.W = wMax n := rfl
  -- unpack the certificate
  rcases hcert _ (grid_mem_boxes hGrid) with hs | ⟨M, hMs, ⟨kind, jj, o⟩, hopt, b, hbx0, hsl0⟩
  · rw [not_isStrip hGrid hNS] at hs; cases hs
  set cB : Box.Ctx := ⟨K, 6 / (nref : ℚ), M, thr⟩ with hcB
  rw [build_eq] at hbx0
  obtain ⟨hAsub, hcard, hm2, hmn⟩ := hInst
  have hDr := Dd_eq hAsub hcard
  have hnpos : 0 < n := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  obtain ⟨hia1, hia39, hiba, hib19, hic19⟩ := hGrid
  have h3k : 3 * kA A ≤ n := by nlinarith
  have h6r : 6 * Rr n A ≤ n := by nlinarith
  have hjj := options_jj hopt
  have hM12 : 12 ≤ M := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hMs
    omega
  -- rational facts
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hq : 0 < q := by rw [hqdef]; positivity
  have hnrefq : (81578 : ℚ) ≤ nref := by exact_mod_cast hnref
  have hnnq : (nref : ℚ) ≤ n := by exact_mod_cast hnn
  have hu1 : 0 < I.u1 := by rw [hIu]; positivity
  have hu1s : I.u1 ≤ 6 / 81578 := by
    rw [hIu]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnrefq
  have hqu1 : q * I.u1 = n / nref := by rw [hqdef, hIu]; field_simp
  have hqu1' : 1 ≤ q * I.u1 := by rw [hqu1, le_div_iff₀ (by linarith)]; linarith
  have c5 : ((ia * n : ℕ) : ℚ) ≤ ((120 * kA A : ℕ) : ℚ) := by exact_mod_cast h1
  have c6 : ((120 * kA A : ℕ) : ℚ) ≤ (((ia + 1) * n : ℕ) : ℚ) := by exact_mod_cast h2
  have c7 : ((ib * n : ℕ) : ℚ) ≤ ((120 * Rr n A : ℕ) : ℚ) := by exact_mod_cast h3
  have c8 : ((120 * Rr n A : ℕ) : ℚ) ≤ (((ib + 1) * n : ℕ) : ℚ) := by exact_mod_cast h4
  have c9 : ((120 * m : ℕ) : ℚ) ≤ (((ic + 1) * n : ℕ) : ℚ) := by exact_mod_cast h6
  have c10 : ((6 * Rr n A : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h6r
  have c11 : ((Dd n A + Rr n A + 1 : ℕ) : ℚ) = (kA A : ℚ) := by exact_mod_cast hDr
  have cia : (1 : ℚ) ≤ ia := by exact_mod_cast hia1
  have cia39 : (ia : ℚ) ≤ 39 := by exact_mod_cast hia39
  have ciba : (ib : ℚ) ≤ ia := by exact_mod_cast hiba
  have cib19 : (ib : ℚ) ≤ 19 := by exact_mod_cast hib19
  push_cast at c5 c6 c7 c8 c9 c10 c11
  -- the box parameters
  set a : ℚ := (ia : ℚ) / 20 with ha
  set bb : ℚ := (ib : ℚ) / 20 with hbb
  set kh : ℚ := a + 1 / 20 with hkh
  set rh : ℚ := min (min (bb + 1 / 20) kh) 1 with hrh
  set d : ℚ := kh - bb with hd
  set muh : ℚ := (ic : ℚ) / 20 + 1 / 20 with hmuh
  set jlo : ℚ := max 0 (muh - (1 - rh)) with hjlo
  set jhi : ℚ := min a muh with hjhi
  have hbp : Box.boxpar (a, bb, (ic : ℚ) / 20) =
      (a, rh, min d 2, min (d - min d 2) 1, muh, jlo, jhi) := rfl
  rw [hbp] at hbx0
  have hdd : min d 2 + min (d - min d 2) 1 = d := by
    have : d ≤ 3 := by rw [hd, hkh]; linarith
    rcases le_total d 2 with h | h
    · rw [min_eq_left h, sub_self, min_eq_left (by norm_num : (0 : ℚ) ≤ 1)]; ring
    · rw [min_eq_right h, min_eq_left (by linarith)]; ring
  -- grid integrality
  have hrh20 : Int20 rh := by
    rw [hrh, hkh]
    exact int20_min (int20_min (int20_nat1 ib) (int20_nat1 ia)) int20_one
  have hmuh20 : Int20 muh := int20_nat1 ic
  have hjlo20 : Int20 jlo :=
    int20_max int20_zero (int20_sub hmuh20 (int20_sub int20_one hrh20))
  have hjhi20 : Int20 jhi := int20_min (int20_nat ia) hmuh20
  set c : Mid.Ctx := ⟨mdlB cB, I.u1, M, cB.THR⟩ with hc
  have hbx : Mid.buildExplicit c (a, rh, min d 2, min (d - min d 2) 1, muh, jlo, jhi) kind jj o
      = some b := hbx0
  set j : ℚ := jlo + (jhi - jlo) * (jj : ℚ) / 12 with hjdef
  set t : ℚ := muh - j with htdef
  have hj3 : 0 < j → 3 * c.u ≤ j := by
    intro hj0
    have := grid_j hjlo20 hjhi20 jj hj0
    show 3 * I.u1 ≤ j
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, p, hp, hbt⟩ := bx_guards hbx j t rfl rfl hj3 hu1
  have hj240 : 1 / 240 ≤ j := grid_j hjlo20 hjhi20 jj g5
  have hjkl : j ≤ a := by
    have : j ≤ jhi := by
      rw [hjdef]
      have : (jj : ℚ) ≤ 12 := by exact_mod_cast hjj
      have : (jhi - jlo) * (jj : ℚ) / 12 ≤ jhi - jlo := by
        have h0 : 0 ≤ jhi - jlo := by linarith
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    exact this.trans (min_le_left _ _)
  -- the instance context
  have hkl' : a * q ≤ (kA A : ℚ) := by rw [ha, hqdef]; nlinarith
  have hrh' : (Rr n A : ℚ) ≤ rh * q := by
    rw [hrh, min_mul_of_nonneg _ _ hq.le, min_mul_of_nonneg _ _ hq.le]
    refine le_min (le_min ?_ ?_) ?_
    · rw [hbb, hqdef]; nlinarith
    · have : (Rr n A : ℚ) + 1 ≤ kA A := by linarith [show (0 : ℚ) ≤ Dd n A from Nat.cast_nonneg _]
      rw [hkh, ha, hqdef]; nlinarith
    · rw [hqdef]; linarith
  have hD' : (Dd n A : ℚ) ≤ d * q := by
    rw [hd, hkh]
    have : bb * q ≤ Rr n A := by rw [hbb, hqdef]; nlinarith
    have : (kA A : ℚ) ≤ (a + 1 / 20) * q := by rw [ha, hqdef]; nlinarith
    nlinarith
  have hd0 : 0 ≤ d := by rw [hd, hkh, hbb, ha]; linarith
  have hd3 : d ≤ 3 := by rw [hd, hkh]; have : 0 ≤ bb := by positivity
                         linarith
  have hTA : (1 - rh) * q - 1 / 3 ≤ ((A.filter IsT).card : ℚ) := by
    rw [filterT_eq hAsub]
    have h := card_TA n A
    have : (((tts n ∩ A).card + Rr n A : ℕ) : ℚ) = (tts n).card := by exact_mod_cast h
    push_cast at this
    have := card_T_ge n
    rw [hqdef] at hrh' ⊢
    nlinarith
  -- plateau constants
  have hE := eMax_le hP (by omega)
  have hW := wMax_thr hP (by omega)
  have hthr : (2 : ℚ) ^ I.W / 2 ≤ cB.THR * (n / 6) ∧
      2 / 3 * (2 : ℚ) ^ I.W + 5 / 3 ≤ cB.THR * (n / 6) := by
    have e1 : cB.THR * (n / 6) = thr * n / nref := by
      show thr * (6 / (nref : ℚ)) * (n / 6) = _; field_simp
    have h2 : (2 : ℚ) ^ I.W ≤ 2 ^ max 5 (wMax n) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have h3 : (0 : ℚ) ≤ 2 ^ I.W := by positivity
    have h4 : ((2 : ℚ) ^ max 5 (wMax n) + 2) ≤ thr * n / nref := by
      rw [le_div_iff₀ (by linarith)]; exact hW
    rw [e1]; constructor <;> linarith
  have hV : ModelValid I (mdlB cB) := by
    refine mdlB_valid cB (by rw [hIN1]; omega) (by rw [hIN2]; exact hnP) ?_ ?_
    · show 533 * I.u1 ≤ 6 * K.eps + K.cU * (6 / (nref : ℚ))
      rw [hIu]
      have : 533 * (6 / (nref : ℚ)) ≤ K.cU * (6 / (nref : ℚ)) :=
        mul_le_mul_of_nonneg_right hcU (by positivity)
      linarith
    · show 400 * I.u1 ≤ 6 * K.eps + K.cT * (6 / (nref : ℚ))
      rw [hIu]
      have : 400 * (6 / (nref : ℚ)) ≤ K.cT * (6 / (nref : ℚ)) :=
        mul_le_mul_of_nonneg_right hcT (by positivity)
      linarith
  have H : BCtxG I cB.THR (mdlB cB) n A a rh d :=
    { hC := ivAt_ok nref n, hthr := hthr, hN1 := by rw [hIN1]; omega,
      hN2 := by rw [hIN2]; exact hnP, hV := hV, hn := ⟨hnn, le_rfl⟩, hA := hAsub,
      hkl := hkl', hkl0 := by rw [ha]; linarith, hrh := hrh', hD := hD', hd0 := hd0, hd3 := hd3,
      hTA := hTA }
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
  have hmq : (m : ℚ) ≤ (j + t) * q := by
    rw [htdef, show j + (muh - j) = muh by ring, hmuh, hqdef]; nlinarith
  -- the slack in product form
  set nd : ℚ := e * I.u1 with hnd
  have hnd' : (I.e : ℚ) ≤ (n : ℚ) / 6 * nd := by
    rw [hIe, hnd, show (n : ℚ) / 6 * (e * I.u1) = e * (q * I.u1) by rw [hqdef]; ring, hqu1,
      show e * ((n : ℚ) / nref) = e * n / nref by ring, le_div_iff₀ (by linarith)]
    linarith
  have hsl' : nd ≤ slackPv K0 b I.u1 0 := by
    rw [slackPv_K0 K hC0 hRES] at hsl0
    rw [hnd, hIu]; linarith
  have hside : (I.e : ℚ) + 24 ≤ (n : ℚ) / 6 / 5 := by
    rw [hIe]
    have h30 : (30 : ℚ) * (e + 24) ≤ nref := by exact_mod_cast hside0
    have : (eMax n : ℚ) * nref + 24 * nref ≤ (e + 24) * n := by nlinarith
    have : ((eMax n : ℚ) + 24) * (30 * (e + 24)) ≤ (e + 24) * n := by nlinarith
    have he24 : (0 : ℚ) < e + 24 := by linarith
    have : ((eMax n : ℚ) + 24) * 30 ≤ n := by nlinarith
    linarith
  have hQU := hV.1
  have hQT := hV.2.2.1
  have hxy : c.xy a rh = _ := xy_eq cB I.u1 M cB.THR a rh
  have hrs0 : 0 ≤ (c.xy a rh).1 := by rw [hxy]; exact hQU a
  have hM2 : 2 ≤ c.M := by show 2 ≤ M; omega
  cases kind with
  | TU =>
    simp only [if_true] at hp
    rw [hxy] at hp
    obtain ⟨hpX, hpP⟩ := getLast?_filter hp
    have hp0 := xgrid_nonneg hpX
    have hsur : cB.THR < (mdlB cB).QU a - (mdlB cB).FT p - rh := by simpa using hpP
    rcases g3.lt_or_eq with ht0 | ht0
    · rw [bx_BF_eq c a rh _ _ j t Kind.TU p o g5 ht0 hM2 hQU hQT hrs0 hp0, hdd] at hbt
      cases hbt
      exact box_TUG H (M := M) hM12 g6 (g7 ht0) g2 hjkl hj240 hm2 hmq hTm hp0 hsur o hnd' hsl'
    · rw [← ht0, bxTail_TU0] at hbt
      cases hbt
  | UU =>
    simp only [reduceCtorEq, if_false] at hp
    rw [hxy] at hp
    obtain ⟨hpX, hpP⟩ := getLast?_filter hp
    have hp0 := xgrid_nonneg hpX
    have hsur : cB.THR < a - (mdlB cB).FU p - 2 * (1 - (mdlB cB).QU a) := by simpa using hpP
    rcases g3.lt_or_eq with ht0 | ht0
    · rw [bx_BF_eq c a rh _ _ j t Kind.UU p o g5 ht0 hM2 hQU hQT hrs0 hp0, hdd] at hbt
      cases hbt
      exact box_UUG H (M := M) hM12 g6 (g7 ht0) g2 hjkl hj240 hm2 hmq hTm hp0 hsur o hnd' hsl'
    · rw [← ht0, bx_UU0_eq c a rh _ _ j p o g5 hM2 hQU hrs0 hp0, hdd] at hbt
      cases hbt
      have hmq' : (m : ℚ) ≤ j * q := by
        have := hmq; rw [← ht0, add_zero] at this; exact this
      exact box_UU0G H (M := M) (by omega) g6 hjkl hm2 hmq' hTm g4 hside hp0 hsur hnd' hsl'

end Erdos883.AsymBoxG
