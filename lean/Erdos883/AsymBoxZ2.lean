import Erdos883.AsymBoxZ1

/-!
# BoxSound tail (G3), part Z2: reduction of `BoxSoundTail` to three core statements

`BCtxZ` is the instance context of a box for `n ≥ P7`: as `BCtxG`, but the model is only required to
be valid for the capped values `ρ̃` (rank form `QValidV` and mass form), the existence threshold has
the extra margin `cR·n` (for the `#{ρ₅ < 1/2} ≤ cR n` vertices, `tu_partner_Z`), and `n ≥ P7`.

The three **core statements** `BoxTailTU`, `BoxTailUU`, `BoxTailUU0` are the `n ≥ P7` analogues of
F6's `box_TU`, `box_UU`, `box_UU0` (generalised in `AsymBoxC4`–`C6`), with the slack in product form
`nd ≤ slackPv K0 b u₁ 0`, `e + 2cR n ≤ q·nd` (the `τ`-reserve pays the tail list and the overflow
insertions, `12 cR ≤ τ`), the tight rule (`kl − 2u₁ ≤ j → 1/5 ≤ 1/2 − dE`), and grid integrality
(`240 j ∈ ℤ`, `20 kl ∈ ℤ`). They are **not proved here** (plan: `agents/g3/NOTES.md`).

`boxSoundTail_of_cores : BoxTailTU → BoxTailUU → BoxTailUU0 → BoxSoundTail` (proved), hence
`boxSound_of_cores : … → BoxSound`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid Erdos883.Link
open Erdos883.Cell Erdos883.Asym.Box Erdos883.MidSound Erdos883.AsymSound Erdos883.AsymZ2

/-- The instance context of a box for `n ≥ P7`. -/
structure BCtxZ (I : Iv) (THR : ℚ) (mdl : Model) (n : ℕ) (A : Finset ℕ) (kl rh d : ℚ) : Prop where
  hC : IvConstsOK I
  hthr : (2 : ℚ) ^ I.W / 2 + cR * n ≤ THR * (n / 6) ∧
    2 / 3 * (2 : ℚ) ^ I.W + 5 / 3 + cR * n ≤ THR * (n / 6)
  hN1 : 4801 ≤ I.N1
  hnP : 37182145 ≤ n
  hQUm : Monotone mdl.QU
  hQTm : Monotone mdl.QT
  hQU0 : ∀ s, 0 ≤ mdl.QU s
  hQT0 : ∀ s, 0 ≤ mdl.QT s
  hQU : QValidV (uns n) ((n : ℚ) / 6) mdl.QU rhoT
  hQT : QValidV (tts n) ((n : ℚ) / 6) mdl.QT rhoT
  hFU : ∀ y, (#((uns n).filter fun v => rhoT v < y) : ℚ) ≤ (n / 6) * mdl.FU y
  hFT : ∀ y, (#((tts n).filter fun v => rhoT v < y) : ℚ) ≤ (n / 6) * mdl.FT y
  hn : InIv I n
  hA : A ⊆ Icc 1 n
  hkl : kl * (n / 6) ≤ (kA A : ℚ)
  hkl0 : 1 / 20 ≤ kl
  hkl20 : ∃ z : ℤ, kl * 20 = z
  hrh20 : ∃ z : ℤ, rh * 20 = z
  hrh : (Rr n A : ℚ) ≤ rh * (n / 6)
  hD : (Dd n A : ℚ) ≤ d * (n / 6)
  hd0 : 0 ≤ d
  hd3 : d ≤ 3
  hTA : (1 - rh) * (n / 6) - 1 / 3 ≤ ((A.filter IsT).card : ℚ)

/-- **Core statement TU** (`n ≥ P7`; open). -/
def BoxTailTU : Prop :=
  ∀ (I : Iv) (THR : ℚ) (mdl : Model) (n : ℕ) (A : Finset ℕ) (kl rh d : ℚ),
    BCtxZ I THR mdl n A kl rh d → ∀ M : ℕ, 12 ≤ M → ∀ j t : ℚ,
    ((M : ℚ) + 2) * I.u1 ≤ j → ((M : ℚ) + 2) * I.u1 ≤ t → t ≤ 1 - rh → j ≤ kl →
    1 / 240 ≤ j → (∃ z : ℤ, j * 240 = z) → (kl - 2 * I.u1 ≤ j → 1 / 5 ≤ 1 / 2 - min d 2) →
    (∃ z : ℤ, t * 240 = z) →
    (2 * I.u1 ≤ t → 1 - rh - 2 * I.u1 ≤ t → 1 / 5 ≤ 3 / 4 - min d 2 - min (d - min d 2) 1) →
    ∀ m : ℕ, 2 ≤ m → (m : ℚ) ≤ (j + t) * (n / 6) → m + 1 + Dd n A ≤ kA A + (A.filter IsT).card →
    ∀ x : ℚ, 1 / 2 ≤ x → THR < mdl.QU kl - mdl.FT x - rh → ∀ (o : Bool) (nd : ℚ),
    (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd → (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5 →
    nd ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M x o) I.u1 0 → Supplies A m

/-- **Core statement UU** (model `t > 0`, `n ≥ P7`; open). -/
def BoxTailUU : Prop :=
  ∀ (I : Iv) (THR : ℚ) (mdl : Model) (n : ℕ) (A : Finset ℕ) (kl rh d : ℚ),
    BCtxZ I THR mdl n A kl rh d → ∀ M : ℕ, 12 ≤ M → ∀ j t : ℚ,
    ((M : ℚ) + 2) * I.u1 ≤ j → ((M : ℚ) + 2) * I.u1 ≤ t → t ≤ 1 - rh → j ≤ kl →
    1 / 240 ≤ j → (∃ z : ℤ, j * 240 = z) → (kl - 2 * I.u1 ≤ j → 1 / 5 ≤ 1 / 2 - min d 2) →
    (∃ z : ℤ, t * 240 = z) →
    (2 * I.u1 ≤ t → 1 - rh - 2 * I.u1 ≤ t → 1 / 5 ≤ 3 / 4 - min d 2 - min (d - min d 2) 1) →
    ∀ m : ℕ, 2 ≤ m → (m : ℚ) ≤ (j + t) * (n / 6) → m + 1 + Dd n A ≤ kA A + (A.filter IsT).card →
    ∀ y : ℚ, 1 / 2 ≤ y → THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl) → ∀ (o : Bool) (nd : ℚ),
    (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd → (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5 →
    nd ≤ slackPv K0 (boxB mdl I.u1 kl rh d j t M y o) I.u1 0 → Supplies A m

/-- **Core statement UU0** (model `t = 0`, `n ≥ P7`; open). -/
def BoxTailUU0 : Prop :=
  ∀ (I : Iv) (THR : ℚ) (mdl : Model) (n : ℕ) (A : Finset ℕ) (kl rh d : ℚ),
    BCtxZ I THR mdl n A kl rh d → ∀ M : ℕ, 2 ≤ M → ∀ j : ℚ,
    ((M : ℚ) + 2) * I.u1 ≤ j → j ≤ kl → 1 / 240 ≤ j → (∃ z : ℤ, j * 240 = z) →
    (kl - 2 * I.u1 ≤ j → 1 / 5 ≤ 1 / 2 - min d 2) →
    ∀ m : ℕ, 2 ≤ m → (m : ℚ) ≤ j * (n / 6) → m + 1 + Dd n A ≤ kA A + (A.filter IsT).card →
    ∀ y : ℚ, 1 / 2 ≤ y → THR < kl - mdl.FU y - 2 * (1 - mdl.QU kl) → ∀ nd : ℚ,
    (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd → (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5 →
    nd ≤ slackPv K0 (boxB0 mdl I.u1 kl rh d j M y) I.u1 0 → Supplies A m

/-! ## Facts about `mdlB` -/

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
lemma mdlB_shape (c : Box.Ctx) : Monotone (mdlB c).QU ∧ Monotone (mdlB c).QT ∧
    (∀ s, 0 ≤ (mdlB c).QU s) ∧ (∀ s, 0 ≤ (mdlB c).QT s) := by
  obtain ⟨m0, r, hVL, hS, hall⟩ := vals_shape
  have hv0 : ∀ p ∈ Box.VALS, 0 ≤ p.1 := fun p hp => (hall p hp).1
  have hvd : ∀ p ∈ Box.VALS, p.1 ≤ 9 / 10 := fun p hp => (hall p hp).2.1
  have eU : ∀ s, (mdlB c).QU s = Qr c.aU 2 s (9 / 10) Box.VALS 0 := fun s => Qm_eq_Qr _ _ _
  have eT : ∀ s, (mdlB c).QT s = Qr c.aT 1 s (9 / 10) Box.VALS 0 := fun s => Qm_eq_Qr _ _ _
  refine ⟨fun s s' hss => ?_, fun s s' hss => ?_, fun s => ?_, fun s => ?_⟩
  · exact (eU s).trans_le ((Qr_mono hS hvd 0 s s' hss).trans_eq (eU s').symm)
  · exact (eT s).trans_le ((Qr_mono hS hvd 0 s s' hss).trans_eq (eT s').symm)
  · rw [eU]; exact Qr_nonneg (by norm_num) hv0 0
  · rw [eT]; exact Qr_nonneg (by norm_num) hv0 0

lemma xgrid_half {x : ℚ} (hx : x ∈ Xgrid) : 1 / 2 ≤ x := by
  unfold Xgrid at hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp at hi
  obtain ⟨k, -, rfl⟩ := hi
  have : (0 : ℚ) ≤ (k : ℚ) / 100 := by positivity
  linarith

lemma grid_j240 {jlo jhi : ℚ} (hlo : Int20 jlo) (hhi : Int20 jhi) (jj : ℕ) :
    ∃ z : ℤ, (jlo + (jhi - jlo) * (jj : ℚ) / 12) * 240 = z := by
  obtain ⟨a, ha⟩ := hlo; obtain ⟨b, hb⟩ := hhi
  exact ⟨12 * a + (b - a) * jj, by push_cast; rw [← ha, ← hb]; ring⟩

/-- The second tight-option rule, read off a passing `buildExplicit` (F6's `bx_guards` does not
export it). -/
theorem bx_tight2 {c : Mid.Ctx} {kl rh dE dS muh jlo jhi : ℚ} {kind : Kind} {jj : ℕ} {o : Bool}
    {b : Built} (h : Mid.buildExplicit c (kl, rh, dE, dS, muh, jlo, jhi) kind jj o = some b)
    (j t : ℚ) (hj : jlo + (jhi - jlo) * (jj : ℚ) / 12 = j) (ht : muh - j = t) :
    2 * c.u ≤ t → 1 - rh - 2 * c.u ≤ t → 1 / 5 ≤ 3 / 4 - dE - dS := by
  intro h1 h2
  unfold Mid.buildExplicit at h
  dsimp only at h
  rw [hj, ht] at h
  by_cases c1 : jhi < jlo
  · rw [if_pos c1] at h; cases h
  rw [if_neg c1] at h
  by_cases c2 : t > 1 - rh ∨ t < 0
  · rw [if_pos c2] at h; cases h
  rw [if_neg c2] at h
  by_cases c3 : t ≥ 2 * c.u ∧ t ≥ 1 - rh - 2 * c.u ∧ 3 / 4 - dE - dS < 1 / 5
  · rw [if_pos c3] at h; cases h
  push Not at c3
  exact c3 h1 h2

/-! ## The generic tail assembly -/

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
set_option maxHeartbeats 4000000 in
/-- **BoxSound for `n ≥ P7` from the three cores, generic plateau.** -/
theorem boxSoundTail_gen (hTU : BoxTailTU) (hUU : BoxTailUU) (hUU0 : BoxTailUU0)
    (K : Box.Consts) (nref : ℕ) (e thr : ℚ)
    (hC0 : K.C0 = 6) (hRES : K.RES = 16) (htail : 12 * cR ≤ K.tail) (heps : 0 ≤ K.eps)
    (hcU : 533 ≤ K.cU) (hcT : 400 ≤ K.cT) (hnref : 81578 ≤ nref) (he0 : 0 ≤ e)
    (hside0 : 60 * (e + 24) ≤ nref) (hthrc : 6 * cR * nref ≤ thr)
    (hcert : Box.boxCertAt K nref e thr [400, 200, 100, 50])
    (n : ℕ) (hnn : nref ≤ n) (hnP : P7 ≤ n) (hP : PlateauOK n nref e thr)
    (hZ : ZBoundAt n K.eps (K.tail / 24))
    (A : Finset ℕ) (m : ℕ) (hInst : Inst n A m) (ia ib ic : ℕ) (hGrid : GridBox ia ib ic)
    (hNS : ¬ StripBox ia ib ic) (hB : InBox n A m ia ib ic) : Supplies A m := by
  set I : Iv := ivAt nref n with hIdef
  have hIu : I.u1 = 6 / (nref : ℚ) := rfl
  have hIN1 : I.N1 = nref := rfl
  have hIe : I.e = eMax n := rfl
  have hIW : I.W = wMax n := rfl
  have hnP' : 37182145 ≤ n := hnP
  rcases hcert _ (grid_mem_boxes hGrid) with hs | ⟨M, hMs, ⟨kind, jj, o⟩, hopt, b, hbx0, hsl0⟩
  · rw [not_isStrip hGrid hNS] at hs; cases hs
  set cB : Box.Ctx := ⟨K, 6 / (nref : ℚ), M, thr⟩ with hcB
  rw [build_eq] at hbx0
  obtain ⟨hAsub, hcard, hm2, hmn⟩ := hInst
  have hDr := Dd_eq hAsub hcard
  have hnpos : 0 < n := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  obtain ⟨hia1, hia39, hiba, hib19, hic19⟩ := hGrid
  have h6r : 6 * Rr n A ≤ n := by nlinarith
  have hjj := options_jj hopt
  have hM12 : 12 ≤ M := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hMs
    omega
  set q : ℚ := (n : ℚ) / 6 with hqdef
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hq : 0 < q := by rw [hqdef]; positivity
  have hnrefq : (81578 : ℚ) ≤ nref := by exact_mod_cast hnref
  have hnnq : (nref : ℚ) ≤ n := by exact_mod_cast hnn
  have hu1 : 0 < I.u1 := by rw [hIu]; positivity
  have hqu1 : q * I.u1 = n / nref := by rw [hqdef, hIu]; field_simp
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
    have : I.u1 ≤ 6 / 81578 := by
      rw [hIu]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnrefq
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, p, hp, hbt⟩ := bx_guards hbx j t rfl rfl hj3 hu1
  have hj240 : 1 / 240 ≤ j := grid_j hjlo20 hjhi20 jj g5
  have hjz : ∃ z : ℤ, j * 240 = z := grid_j240 hjlo20 hjhi20 jj
  have htz : ∃ z : ℤ, t * 240 = z := by
    obtain ⟨zj, hzj⟩ := hjz
    obtain ⟨zm, hzm⟩ := hmuh20
    exact ⟨12 * zm - zj, by rw [htdef]; push_cast; rw [← hzj, ← hzm]; ring⟩
  have g8 : 2 * I.u1 ≤ t → 1 - rh - 2 * I.u1 ≤ t →
      1 / 5 ≤ 3 / 4 - min d 2 - min (d - min d 2) 1 := bx_tight2 hbx j t rfl rfl
  have hjkl : j ≤ a := by
    have : j ≤ jhi := by
      rw [hjdef]
      have : (jj : ℚ) ≤ 12 := by exact_mod_cast hjj
      have : (jhi - jlo) * (jj : ℚ) / 12 ≤ jhi - jlo := by
        have h0 : 0 ≤ jhi - jlo := by linarith
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    exact this.trans (min_le_left _ _)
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
  have hcR : (0 : ℚ) < cR := by unfold cR; norm_num
  have hthr : (2 : ℚ) ^ I.W / 2 + cR * n ≤ cB.THR * (n / 6) ∧
      2 / 3 * (2 : ℚ) ^ I.W + 5 / 3 + cR * n ≤ cB.THR * (n / 6) := by
    have e1 : cB.THR * (n / 6) = thr * n / nref := by
      show thr * (6 / (nref : ℚ)) * (n / 6) = _; field_simp
    have h2 : (2 : ℚ) ^ I.W ≤ 2 ^ max 5 (wMax n) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have h3 : (0 : ℚ) ≤ 2 ^ I.W := by positivity
    have h4 : ((2 : ℚ) ^ max 5 (wMax n) + 2) ≤ thr * n / nref := by
      rw [le_div_iff₀ (by linarith)]; exact hW
    have hc6 : 6 * (cR * n) ≤ thr * n / nref := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_right hthrc hnq.le
      nlinarith
    rw [e1]; constructor <;> nlinarith
  have hZV : ZValidAt cB n :=
    { hn0 := hnpos, hu := div_le_div_of_nonneg_left (by norm_num) (by linarith) hnnq,
      hcU := hcU, hcT := hcT, heps := heps, hZU := hZ.1, hZT := hZ.2.1 }
  obtain ⟨hQUm, hQTm, hQU0, hQT0⟩ := mdlB_shape cB
  have H : BCtxZ I cB.THR (mdlB cB) n A a rh d :=
    { hC := ivAt_ok nref n, hthr := hthr, hN1 := by rw [hIN1]; omega, hnP := hnP',
      hQUm := hQUm, hQTm := hQTm, hQU0 := hQU0, hQT0 := hQT0,
      hQU := mdlB_qvalidV_U hZV, hQT := mdlB_qvalidV_T hZV,
      hFU := mdlB_massV_U hZV, hFT := mdlB_massV_T hZV,
      hn := ⟨hnn, le_rfl⟩, hA := hAsub, hkl := hkl', hkl0 := by rw [ha]; linarith,
      hkl20 := ⟨ia, by rw [ha]; push_cast; ring⟩, hrh20 := hrh20, hrh := hrh', hD := hD', hd0 := hd0, hd3 := hd3,
      hTA := hTA }
  have hTm : m + 1 + Dd n A ≤ kA A + (A.filter IsT).card := by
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
    have hTA' := card_TA n A
    omega
  have hmq : (m : ℚ) ≤ (j + t) * q := by
    rw [htdef, show j + (muh - j) = muh by ring, hmuh, hqdef]; nlinarith
  -- the slack in product form
  set nd : ℚ := e * I.u1 + K.tail with hnd
  have hnd' : (I.e : ℚ) + 2 * cR * n ≤ (n : ℚ) / 6 * nd := by
    have hEq : (eMax n : ℚ) ≤ e * (q * I.u1) := by
      rw [hqu1, show e * ((n : ℚ) / nref) = e * n / nref by ring, le_div_iff₀ (by linarith)]
      linarith
    have : (n : ℚ) / 6 * nd = e * (q * I.u1) + K.tail * q := by rw [hnd, hqdef]; ring
    rw [this, hIe]
    have : 2 * cR * n ≤ K.tail * q := by
      rw [hqdef]; have := mul_le_mul_of_nonneg_right htail hnq.le; nlinarith
    linarith
  have hsl' : nd ≤ slackPv K0 b I.u1 0 := by
    rw [slackPv_K0 K hC0 hRES] at hsl0
    rw [hnd, hIu]; linarith
  have hside : (I.e : ℚ) + 2 * cR * n + 24 ≤ (n : ℚ) / 6 / 5 := by
    rw [hIe]
    have h60 : (60 : ℚ) * (e + 24) ≤ nref := by exact_mod_cast hside0
    have he24 : (0 : ℚ) < e + 24 := by linarith
    have hE0 : (0 : ℚ) ≤ eMax n := Nat.cast_nonneg _
    have k1 : ((eMax n : ℚ) + 24) * nref ≤ (e + 24) * n := by
      have : (24 : ℚ) * nref ≤ 24 * n := by linarith
      calc ((eMax n : ℚ) + 24) * nref = (eMax n : ℚ) * nref + 24 * nref := by ring
        _ ≤ e * n + 24 * n := by linarith
        _ = (e + 24) * n := by ring
    have k2 : ((eMax n : ℚ) + 24) * (60 * (e + 24)) ≤ ((eMax n : ℚ) + 24) * nref :=
      mul_le_mul_of_nonneg_left h60 (by linarith)
    have k3 : (((eMax n : ℚ) + 24) * 60) * (e + 24) ≤ n * (e + 24) := by
      calc (((eMax n : ℚ) + 24) * 60) * (e + 24) = ((eMax n : ℚ) + 24) * (60 * (e + 24)) := by ring
        _ ≤ (e + 24) * n := k2.trans k1
        _ = n * (e + 24) := by ring
    have k4 : ((eMax n : ℚ) + 24) * 60 ≤ n := le_of_mul_le_mul_right k3 he24
    have k5 : 2 * cR * n ≤ n / 60 := by
      have : 2 * cR ≤ 1 / 60 := by unfold cR; norm_num
      have := mul_le_mul_of_nonneg_right this hnq.le
      linarith
    linarith
  have hxy : c.xy a rh = _ := xy_eq cB I.u1 M cB.THR a rh
  have hrs0 : 0 ≤ (c.xy a rh).1 := by rw [hxy]; exact hQU0 a
  have hM2 : 2 ≤ c.M := by show 2 ≤ M; omega
  cases kind with
  | TU =>
    simp only [if_true] at hp
    rw [hxy] at hp
    obtain ⟨hpX, hpP⟩ := getLast?_filter hp
    have hp0 := xgrid_nonneg hpX
    have hsur : cB.THR < (mdlB cB).QU a - (mdlB cB).FT p - rh := by simpa using hpP
    rcases g3.lt_or_eq with ht0 | ht0
    · rw [bx_BF_eq c a rh _ _ j t Kind.TU p o g5 ht0 hM2 hQU0 hQT0 hrs0 hp0, hdd] at hbt
      cases hbt
      exact hTU I cB.THR (mdlB cB) n A a rh d H M hM12 j t g6 (g7 ht0) g2 hjkl hj240 hjz g4 htz g8
        m hm2 hmq hTm p (xgrid_half hpX) hsur o nd hnd' hside hsl'
    · rw [← ht0, bxTail_TU0] at hbt
      cases hbt
  | UU =>
    simp only [reduceCtorEq, if_false] at hp
    rw [hxy] at hp
    obtain ⟨hpX, hpP⟩ := getLast?_filter hp
    have hp0 := xgrid_nonneg hpX
    have hsur : cB.THR < a - (mdlB cB).FU p - 2 * (1 - (mdlB cB).QU a) := by simpa using hpP
    rcases g3.lt_or_eq with ht0 | ht0
    · rw [bx_BF_eq c a rh _ _ j t Kind.UU p o g5 ht0 hM2 hQU0 hQT0 hrs0 hp0, hdd] at hbt
      cases hbt
      exact hUU I cB.THR (mdlB cB) n A a rh d H M hM12 j t g6 (g7 ht0) g2 hjkl hj240 hjz g4 htz g8
        m hm2 hmq hTm p (xgrid_half hpX) hsur o nd hnd' hside hsl'
    · rw [← ht0, bx_UU0_eq c a rh _ _ j p o g5 hM2 hQU0 hrs0 hp0, hdd] at hbt
      cases hbt
      have hmq' : (m : ℚ) ≤ j * q := by
        have := hmq; rw [← ht0, add_zero] at this; exact this
      exact hUU0 I cB.THR (mdlB cB) n A a rh d H M (by omega) j g6 hjkl hj240 hjz g4
        m hm2 hmq' hTm p (xgrid_half hpX) hsur nd hnd' hside hsl'

/-- **`BoxSoundTail` from the three cores.** -/
theorem boxSoundTail_of_cores (hTU : BoxTailTU) (hUU : BoxTailUU) (hUU0 : BoxTailUU0) :
    BoxSoundTail := by
  intro p hp hcert n hn hnP hP hZ A m hI ia ib ic hG hNS hB
  simp only [plateaus, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals
    exact boxSoundTail_gen hTU hUU hUU0 _ _ _ _ rfl rfl (by norm_num [K1, Ktail, cR])
      (by norm_num [K1, Ktail]) (by norm_num [K1, Ktail]) (by norm_num [K1, Ktail]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [cR]) hcert n hn hnP hP hZ A m hI ia ib ic hG hNS hB

/-- **`BoxSound` from the three tail cores.** -/
theorem boxSound_of_cores (hTU : BoxTailTU) (hUU : BoxTailUU) (hUU0 : BoxTailUU0) : BoxSound :=
  boxSound_of_tail (boxSoundTail_of_cores hTU hUU hUU0)

end Erdos883.AsymBoxG
