import Erdos883.AsymBoxCertK
import Erdos883.AsymBoxCertV

/-! # BoxCertificates infrastructure (G5), part S: soundness of the kernel checker

* `build_eqL` : `Box.buildExplicit c = Mid.buildExplicit` with the literal-table model `mdlL c`;
* `mdlL_eqF` : the binary-search model `mdlF` (plateau trees, `PlatOK`) is the table model;
* `oneOK_sound`, `segOK_sound` : a passing check gives the box clause `BoxP` of `Box.boxCertAt`
  (via `Mid.fastSlack_le` and `slackPv K = slackPv K0 - τ` for `C0 = 6`, `RES = 16`);
* `certAt_of` : `Box.boxCertAt K nref e thr [400,200,100,50]` from `BoxP` on every grid box. -/

namespace Erdos883.AsymBoxCert


open Erdos883.Asym Erdos883.Asym.Box Erdos883.Mid Erdos883.AsymSound Erdos883.AsymBoxG

/-! Never unfold `Box.Qm`/`Box.Fm` next to a different matcher: the kernel then reduces the
discriminant, i.e. evaluates `Box.VALS` (insertion sort, > 6 GB). `VALS` is only rewritten as an
opaque argument. -/

theorem Qr_cum (a tot s d : ℚ) : ∀ (L : List (ℚ × ℚ)) (acc : ℚ),
    Qr a tot s d L acc = QrT a s d (Box.cumL tot L acc)
  | [], _ => rfl
  | (v, m) :: r, acc => by
    simp only [Qr, Box.cumL, QrT]
    rw [Qr_cum a tot s d r]

theorem Qm_two (a s : ℚ) : Box.Qm a 2 s = QmT CUM2lit a s := by
  rw [Qm_eq_Qr, Qr_cum, VALS_eq, cum2_eq]; rfl

theorem Qm_one (a s : ℚ) : Box.Qm a 1 s = QmT CUM1lit a s := by
  rw [Qm_eq_Qr, Qr_cum, VALS_eq, cum1_eq]; rfl

theorem Fm_G (a tot y : ℚ) : Box.Fm a tot y = FmG Box.VALS a tot y := rfl

theorem Fm_eqT (a tot y : ℚ) : Box.Fm a tot y = FmT a tot y := by
  rw [Fm_G, VALS_eq]; rfl

theorem mdlB_eq (c : Box.Ctx) : mdlB c = mdlL c := by
  have e1 : c.QU = fun s => QmT CUM2lit c.aU s := funext fun s => Qm_two c.aU s
  have e2 : c.QT = fun s => QmT CUM1lit c.aT s := funext fun s => Qm_one c.aT s
  have e3 : c.FmU = fun y => FmT c.aU 2 y := funext fun y => Fm_eqT c.aU 2 y
  have e4 : c.FmT = fun y => FmT c.aT 1 y := funext fun y => Fm_eqT c.aT 1 y
  show (⟨c.QU, c.QT, c.FmU, c.FmT⟩ : Model) = _
  rw [e1, e2, e3, e4]; rfl

attribute [local irreducible] Box.Qm Box.Fm Box.VALS in
theorem build_eqB (c : Box.Ctx) (box : ℚ × ℚ × ℚ) (kind : Kind) (jj : ℕ) (o : Bool) :
    Box.buildExplicit c box kind jj o =
      Mid.buildExplicit ⟨mdlB c, c.u, c.M, c.THR⟩ (Box.boxpar box) kind jj o := rfl

theorem build_eqL (c : Box.Ctx) (box : ℚ × ℚ × ℚ) (kind : Kind) (jj : ℕ) (o : Bool) :
    Box.buildExplicit c box kind jj o =
      Mid.buildExplicit ⟨mdlL c, c.u, c.M, c.THR⟩ (Box.boxpar box) kind jj o := by
  rw [build_eqB, mdlB_eq]

theorem slack_of_fast {K : Consts} (hC0 : K.C0 = 6) (hRES : K.RES = 16) (b : Built) (uw e : ℚ)
    (h : K.tail ≤ fastSlack b uw e) : 0 ≤ slackPv K b uw e := by
  have h1 := fastSlack_le b uw e
  have h2 : slackPv K b uw e = slackPv K0 b uw e - K.tail := by
    unfold slackPv; simp only [hC0, hRES, K0]; ring
  linarith

/-! ## The binary-search model equals the table model -/

theorem adjLe_pairwise : ∀ L : List (ℚ × ℚ), adjLe L = true → L.Pairwise (fun a b => a.1 ≤ b.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [adjLe, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := adjLe_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact le_trans h.1 ((List.pairwise_cons.1 ih).1 c hc)

theorem q_eq : ∀ (T : QTree), T.inord.Pairwise (fun a b => a.1 ≤ b.1) → ∀ s : ℚ,
    T.q s = (T.inord.find? (fun e => decide (s ≤ e.1))).map Prod.snd
  | .lf, _, _ => rfl
  | .nd k p l r, hs, s => by
    simp only [QTree.inord] at hs ⊢
    rw [List.pairwise_append] at hs
    obtain ⟨hl, hr, hlr⟩ := hs
    have hr' := List.pairwise_cons.1 hr
    simp only [QTree.q]
    rw [List.find?_append]
    by_cases h : s ≤ k
    · rw [if_pos h, q_eq l hl s]
      simp only [List.find?_cons, h, decide_true]
      cases List.find? (fun e => decide (s ≤ e.1)) l.inord <;> rfl
    · rw [if_neg h, q_eq r hr'.2 s]
      have hn : List.find? (fun e => decide (s ≤ e.1)) l.inord = none := by
        rw [List.find?_eq_none]
        intro e he
        have := hlr e he (k, p) List.mem_cons_self
        simp only [decide_eq_true_eq]
        intro hse; exact h (le_trans hse this)
      simp [hn, List.find?_cons, h]

theorem QrT_find (a s d : ℚ) : ∀ C : List (ℚ × ℚ),
    QrT a s d C = (((C.map fun c => (a + c.2, c.1)).find? (fun e => decide (s ≤ e.1))).map
      Prod.snd).getD d
  | [] => rfl
  | c :: C => by
    simp only [QrT, List.map_cons, List.find?_cons]
    by_cases h : s ≤ a + c.2
    · simp [h]
    · simp only [h, if_false, decide_false]; exact QrT_find a s d C

theorem gsum_pre : ∀ (L : List (ℚ × ℚ)), L.Pairwise (fun a b => a.1 ≤ b.1) → ∀ (y acc : ℚ),
    acc + gsum L y =
      (((pre L acc).find? (fun e => decide (y ≤ e.1))).map Prod.snd).getD (acc + (L.map Prod.snd).sum)
  | [], _, y, acc => by simp [gsum_nil, pre]
  | (v, m) :: r, hs, y, acc => by
    have hs' := List.pairwise_cons.1 hs
    simp only [pre, List.find?_cons]
    by_cases h : y ≤ v
    · have h0 : gsum ((v, m) :: r) y = 0 := gsum_eq_zero (fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact h
        · exact le_trans h (hs'.1 p hp))
      simp [h, h0]
    · rw [gsum_cons, if_pos (lt_of_not_ge h)]
      simp only [h, decide_false]
      have := gsum_pre r hs'.2 y (acc + m)
      simp only [List.map_cons, List.sum_cons]
      rw [show acc + (m + (List.map Prod.snd r).sum) = acc + m + (List.map Prod.snd r).sum by ring,
        ← this]
      ring

theorem FmT_F (a tot y : ℚ) : FmT a tot y = FmF a tot y := by
  have hV : VALSlit.Pairwise (fun a b => a.1 ≤ b.1) :=
    (adjOK_sound _ adjOK_VALSlit).1.imp (fun h => le_of_lt h)
  have hP : TFlit.inord.Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [tf_inord]; exact adjLe_pairwise _ pre_sorted
  have hg := gsum_pre VALSlit hV y 0
  rw [pre_eq, vals_total, zero_add, zero_add] at hg
  have e1 : FmT a tot y = if y ≤ 1 / 2 then 0 else a + tot * gsum VALSlit y := rfl
  rw [e1, FmF, q_eq TFlit hP y, tf_inord, hg]

theorem mdlL_eqF {K : Consts} {nref : ℕ} {TU TT : QTree} (hP : PlatOK K nref TU TT) (thr : ℚ)
    (M : ℕ) : mdlL (ctxOf K nref thr M) = mdlF K nref TU TT := by
  obtain ⟨hU, hUs, hT, hTs⟩ := hP
  have eU : ∀ s, QmT CUM2lit (ctxOf K nref thr M).aU s = (TU.q s).getD (9 / 10) := by
    intro s
    rw [q_eq TU (adjLe_pairwise _ hUs) s, hU]
    exact QrT_find _ _ _ _
  have eT : ∀ s, QmT CUM1lit (ctxOf K nref thr M).aT s = (TT.q s).getD (9 / 10) := by
    intro s
    rw [q_eq TT (adjLe_pairwise _ hTs) s, hT]
    exact QrT_find _ _ _ _
  unfold mdlL mdlF
  simp only [eU, eT, FmT_F]
  rfl

/-- The clause of `Box.boxCertAt` for one box. -/
def BoxP (K : Consts) (nref : ℕ) (e thr : ℚ) (box : ℚ × ℚ × ℚ) : Prop :=
  isStrip box = true ∨
    ∃ M' ∈ MsB, ∃ opt ∈ options, ∃ b : Built,
      buildExplicit ⟨K, 6 / (nref : ℚ), M', thr⟩ box opt.1 opt.2.1 opt.2.2 = some b ∧
      0 ≤ slackPv K b (6 / (nref : ℚ)) e

theorem oneOK_sound {K : Consts} (hC0 : K.C0 = 6) (hRES : K.RES = 16) {nref : ℕ} {e thr : ℚ}
    {TU TT : QTree} (hP : PlatOK K nref TU TT) {box : ℚ × ℚ × ℚ} {h : Hint}
    (hok : oneOK K nref e thr TU TT box h = true) : BoxP K nref e thr box := by
  unfold oneOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hM, hopt⟩, hb⟩ := hok
  split at hb
  · exact absurd hb (by simp)
  · rename_i b hbe
    simp only [decide_eq_true_eq] at hb
    refine Or.inr ⟨h.1, hM, h.2, hopt, b, ?_, slack_of_fast hC0 hRES b _ e hb⟩
    rw [build_eqL]
    have := mdlL_eqF hP thr h.1
    unfold ctxOf at this
    rw [this]
    exact hbe

theorem segOK_sound {K : Consts} (hC0 : K.C0 = 6) (hRES : K.RES = 16) {nref : ℕ} {e thr : ℚ}
    {TU TT : QTree} (hP : PlatOK K nref TU TT) {ia ib ic0 : ℕ} {hs : List Hint}
    (h : segOK K nref e thr TU TT ia ib ic0 hs = true) {n : ℕ} (hn : hs.length = n) :
    ∀ ic, ic0 ≤ ic → ic < ic0 + n → BoxP K nref e thr (gbox ia ib ic) := by
  intro ic h1 h2
  subst hn
  unfold segOK at h
  rw [List.all_eq_true] at h
  have hk := h (ic - ic0) (List.mem_range.2 (by omega))
  rw [show ic0 + (ic - ic0) = ic by omega] at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact Or.inl hk
  · split at hk
    · exact oneOK_sound hC0 hRES hP hk
    · exact absurd hk (by simp)

theorem mem_boxes {box : ℚ × ℚ × ℚ} (h : box ∈ Box.boxes) :
    ∃ ia ib ic, GridBox ia ib ic ∧ box = gbox ia ib ic := by
  unfold Box.boxes at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨ia, hia, ib, hib, ic, hic, hb⟩ := h
  split_ifs at hb with hlt
  · simp only [Option.some.injEq] at hb
    subst hb
    refine ⟨ia + 1, ib, ic, ⟨by omega, by omega, ?_, by omega, by omega⟩, rfl⟩
    have h1 : ((ib : ℕ) : ℚ) / 20 < ((ia + 1 : ℕ) : ℚ) / 20 + Box.H := lt_of_lt_of_le hlt (min_le_left _ _)
    unfold Box.H at h1
    have h2 : ((ib : ℕ) : ℚ) < ((ia + 1 : ℕ) : ℚ) + 1 := by linarith
    have h3 : ib < ia + 1 + 1 := by exact_mod_cast h2
    omega

/-- **`Box.boxCertAt` from the box clauses on the grid.** -/
theorem certAt_of {K : Consts} {nref : ℕ} {e thr : ℚ}
    (h : ∀ ia ib ic, GridBox ia ib ic → BoxP K nref e thr (gbox ia ib ic)) :
    boxCertAt K nref e thr MsB := by
  intro box hbox
  obtain ⟨ia, ib, ic, hg, rfl⟩ := mem_boxes hbox
  exact h ia ib ic hg

end Erdos883.AsymBoxCert
