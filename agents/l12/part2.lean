/-! ## Goodness transfer along an injective demand map -/

/-- **Core transfer.** Model groups `gs` (contiguous on `[0, M)`, weighted Hall test `goodWm`),
an injective map `τ` of the `m` actual demands into `[0, M)`, and every group containing `τ d`
has value `≤ lam d`: then `lam` is good. -/
theorem good_core {m M : ℕ} {lam : ℕ → ℕ} (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true)
    (hg : goodWm M gs = true) (hmM : m ≤ M) (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M)
    (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 → g.2.2 ≤ lam d) : GoodList m lam := by
  classical
  intro v
  by_cases hv : m ≤ v
  · exact (card_le_card (filter_subset _ _)).trans ((card_range m).le.trans hv)
  have hsub : ((range m).filter fun d => lam d ≤ v).image τ ⊆
      (gs.filter fun g => decide (g.2.2 ≤ v)).foldr (fun g acc => Icc g.1 g.2.1 ∪ acc) ∅ := by
    intro e he
    rw [mem_image] at he
    obtain ⟨d, hd, rfl⟩ := he
    rw [mem_filter, mem_range] at hd
    obtain ⟨g, hgm, h1, h2⟩ := contig_cover gs 0 M hc (τ d) (Nat.zero_le _) (hτ d hd.1)
    exact mem_foldr (List.mem_filter.2 ⟨hgm, by simpa using (hval d hd.1 g hgm h1 h2).trans hd.2⟩)
      h1 h2
  have hinj' : Set.InjOn τ (((range m).filter fun d => lam d ≤ v : Finset ℕ) : Set ℕ) := by
    intro d hd d' hd' h
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hd hd'
    exact hinj d hd.1 d' hd'.1 h
  rw [← card_image_of_injOn hinj']
  refine (card_le_card hsub).trans ((card_foldr_le _).trans ?_)
  have h1 : ((gs.filter fun g => decide (g.2.2 ≤ v)).map fun g => g.2.1 + 1 - g.1).sum =
      cntLe gs v := rfl
  rw [h1, cntLe_filter_lt gs (show v < M by omega)]
  exact cntLe_le _ hg v

/-! ## One demand from two dominated sockets -/

theorem entry_le {nH nE n : ℕ} {uL tL uL' tL' : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnE : nE ≤ n) (hsu : uL'.Sublist uL) (hst : tL'.Sublist tL)
    {A : Finset ℕ} {b : ℕ → ℕ} {tE : ℕ} {blk : Finset ℕ} {D1 pen d : ℕ} (hD : Dd n A ≤ D1)
    (hpen : Rr n A + blk.card ≤ pen) {P Q x y : Bool × ℕ} (hP : DLe P x) (hQ : DLe Q y)
    (h0 : RelD uL' tL' (b d) x) (h1 : RelD uL' tL' (b (d + 1)) y) :
    entryP nE W2 QU QT D1 pen (decide (d < tE)) P Q ≤ (demand A b tE blk d).card := by
  have r0 := relD_mono hsu hst hP.1 hP.2 h0
  have r1 := relD_mono hsu hst hQ.1 hQ.2 h1
  have key := modelP_le hd.hv hd.hR hd.hW2 hnE b (fun i => if i = d then P else Q) tE blk hD hpen d
    (by simpa using r0) (by simpa [show d + 1 ≠ d by omega] using r1)
  rw [modelP_eq_entry] at key
  simpa [show d + 1 ≠ d by omega] using key

/-- A value `v` bounds demand `d` (with actual socket descriptors `bmA`). -/
def Bnd (nE W2 QU QT D1 pen tE : ℕ) (bmA : ℕ → Bool × ℕ) (d v : ℕ) : Prop :=
  v = 0 ∨ ∃ P Q, v ≤ entryP nE W2 QU QT D1 pen (decide (d < tE)) P Q ∧ DLe P (bmA d) ∧
    DLe Q (bmA (d + 1))

theorem bnd_gvalTU {nE W2 QU QT D1 pen NT r1 k0 j t X tE : ℕ} {bmA : ℕ → Bool × ℕ}
    {g : ℕ × ℕ} {e d : ℕ} (h1 : g.1 ≤ e) (h2 : e ≤ g.2)
    (hdom0 : DLe (bmTU NT r1 k0 j t X e) (bmA d))
    (hdom1 : DLe (bmTU NT r1 k0 j t X (e + 1)) (bmA (d + 1))) (hk : d < tE ↔ e < t) :
    Bnd nE W2 QU QT D1 pen tE bmA d (gvalTU nE W2 QU QT D1 pen NT r1 k0 j t X g) := by
  unfold gvalTU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg
    obtain ⟨⟨hra, hrb⟩, hkind⟩ := hreg
    have ea := envTU_le (NT := NT) (r1 := r1) (k0 := k0) (X := X) hra h1 h2
    have eb := envTU_le (NT := NT) (r1 := r1) (k0 := k0) (X := X) hrb
      (by omega : g.1 + 1 ≤ e + 1) (by omega : e + 1 ≤ g.2 + 1)
    have hkk : decide (g.1 < t) = decide (d < tE) := by
      by_cases hdt : d < tE
      · have := hk.1 hdt; simp only [hdt, decide_true, decide_eq_true_eq]; omega
      · have := mt hk.2 hdt; simp only [hdt, decide_false, decide_eq_false_iff_not]; omega
    right
    rw [hkk]
    exact ⟨_, _, le_rfl, DLe.trans ea hdom0, DLe.trans eb hdom1⟩
  · left; rfl

theorem bnd_gvalUU {nE W2 QU QT D1 pen NT r1 k0 j t Y tE : ℕ} {bmA : ℕ → Bool × ℕ}
    {g : ℕ × ℕ} {e d : ℕ} (h1 : g.1 ≤ e) (h2 : e ≤ g.2)
    (hdom0 : DLe (bmUU NT r1 k0 j t Y e) (bmA d))
    (hdom1 : DLe (bmUU NT r1 k0 j t Y (e + 1)) (bmA (d + 1))) (hk : d < tE ↔ e < uuE t) :
    Bnd nE W2 QU QT D1 pen tE bmA d (gvalUU nE W2 QU QT D1 pen NT r1 k0 j t Y g) := by
  unfold gvalUU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg
    obtain ⟨⟨hra, hrb⟩, hkind⟩ := hreg
    have ea := envUU_le (NT := NT) (r1 := r1) (Y := Y) hra h1 h2
    have eb := envUU_le (NT := NT) (r1 := r1) (Y := Y) hrb
      (by omega : g.1 + 1 ≤ e + 1) (by omega : e + 1 ≤ g.2 + 1)
    have hkk : decide (g.1 < uuE t) = decide (d < tE) := by
      by_cases hdt : d < tE
      · have := hk.1 hdt; simp only [hdt, decide_true, decide_eq_true_eq]; omega
      · have := mt hk.2 hdt; simp only [hdt, decide_false, decide_eq_false_iff_not]; omega
    right
    rw [hkk]
    exact ⟨_, _, le_rfl, DLe.trans ea hdom0, DLe.trans eb hdom1⟩
  · left; rfl

theorem gvalTU_zero {nE W2 QU QT D1 pen NT r1 k0 j t X : ℕ} {g : ℕ × ℕ} (h : t + j ≤ g.2 + 1) :
    gvalTU nE W2 QU QT D1 pen NT r1 k0 j t X g = 0 := by
  unfold gvalTU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, regTU, decide_eq_true_eq] at hreg
    omega
  · rfl

theorem gvalUU_zero {nE W2 QU QT D1 pen NT r1 k0 j t Y : ℕ} {g : ℕ × ℕ} (hj : 1 ≤ j)
    (h : t + j ≤ g.2 + 1) : gvalUU nE W2 QU QT D1 pen NT r1 k0 j t Y g = 0 := by
  unfold gvalUU
  split_ifs with hreg
  · simp only [Bool.and_eq_true, regUU, decide_eq_true_eq] at hreg
    omega
  · rfl

/-- Family-C slot value: both block-extra orders and both link-extra orders. -/
def lamC (nE W2 QU QT D1 pen : ℕ) (P Q P' Q' : Bool × ℕ) : ℕ :=
  min (min (entryP nE W2 QU QT D1 pen true P Q) (entryP nE W2 QU QT D1 pen true Q P))
    (min (entryP nE W2 QU QT D1 pen false P' Q') (entryP nE W2 QU QT D1 pen false Q' P'))

theorem bnd_lamC {nE W2 QU QT D1 pen tE : ℕ} {bmA : ℕ → Bool × ℕ} {d : ℕ}
    {P Q P' Q' : Bool × ℕ}
    (h : (d < tE ∧ SlotOK P Q (bmA d) (bmA (d + 1))) ∨
      (¬ d < tE ∧ SlotOK P' Q' (bmA d) (bmA (d + 1)))) :
    Bnd nE W2 QU QT D1 pen tE bmA d (lamC nE W2 QU QT D1 pen P Q P' Q') := by
  right
  unfold lamC
  rcases h with ⟨hd, h | h⟩ | ⟨hd, h | h⟩
  · refine ⟨P, Q, ?_, h.1, h.2⟩; simp only [hd, decide_true]; omega
  · refine ⟨Q, P, ?_, h.1, h.2⟩; simp only [hd, decide_true]; omega
  · refine ⟨P', Q', ?_, h.1, h.2⟩; simp only [hd, decide_false]; omega
  · refine ⟨Q', P', ?_, h.1, h.2⟩; simp only [hd, decide_false]; omega

/-! ## From model groups to `Supplies` -/

theorem good_generic {nH nE n m M : ℕ} {uL tL uL' tL' : List ℕ} {W W2 QU QT : ℕ}
    (hd : DataOK nH uL tL W W2 QU QT) (hnE : nE ≤ n) (hsu : uL'.Sublist uL) (hst : tL'.Sublist tL)
    {A : Finset ℕ} {b : ℕ → ℕ} {tE : ℕ} {blk : Finset ℕ} {D1 pen : ℕ} {bmA : ℕ → Bool × ℕ}
    (hD : Dd n A ≤ D1) (hpen : Rr n A + blk.card ≤ pen)
    (hrel : ∀ i ≤ m, RelD uL' tL' (b i) (bmA i))
    (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true) (hg : goodWm M gs = true) (hmM : m ≤ M)
    (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M) (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 →
      Bnd nE W2 QU QT D1 pen tE bmA d g.2.2) :
    HasGoodBounds m (demand A b tE blk) := by
  refine ⟨fun d => (demand A b tE blk d).card, fun _ _ => le_rfl,
    good_core gs hc hg hmM τ hτ hinj ?_⟩
  intro d hdm g hgm h1 h2
  rcases hval d hdm g hgm h1 h2 with h0 | ⟨P, Q, hv, hP, hQ⟩
  · rw [h0]; exact Nat.zero_le _
  · exact hv.trans (entry_le hd hnE hsu hst hD hpen hP hQ (hrel d (by omega)) (hrel (d + 1) hdm))

/-! ## The actual strategies -/

/-- Common data of a leaf: certificate data, the actual set `A` and the rank lists on `[1, n]`. -/
structure Ctx (nH n : ℕ) (uL tL : List ℕ) (W W2 QU QT : ℕ) (A : Finset ℕ) : Prop where
  hd : DataOK nH uL tL W W2 QU QT
  hn : n ≤ nH
  hA : A ⊆ Icc 1 n
  hcard : f n < A.card

theorem Ctx.hv' {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) :
    Valid n (uL.filter fun x => decide (x ≤ n)) (tL.filter fun x => decide (x ≤ n)) :=
  valid_filter c.hd.hv c.hn

/-- Basic counting facts in a context. -/
theorem Ctx.facts {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) :
    Dd n A + Rr n A + 1 ≤ (uL.filter fun x => decide (x ≤ n)).length ∧
      (uL.filter fun x => decide (x ≤ n)).length ≤ uL.length ∧
      Rr n A ≤ (n + 3) / 6 ∧ (n + 3) / 6 ≤ (nH + 3) / 6 := by
  have hkc := key_count c.hA c.hcard
  have hSlen := S_length c.hv' c.hA (n := n)
  have hSle := S_length_le c.hv' (A := A)
  refine ⟨by omega, List.filter_sublist.length_le, ?_, Nat.div_le_div_right (by have := c.hn; omega)⟩
  rw [← card_tts]; exact card_le_card sdiff_subset

/-- Facts on units of rank `≥ k0`: `T`-coprimality count and non-coprime units. -/
theorem Ctx.units {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) {nE k0 : ℕ} (hnE : nE ≤ n) :
    (∀ x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1),
      lt1 nE W (qv QU (k0 - 1)) ≤ ((tts n).filter fun y => Nat.Coprime x y).card) ∧
    (∀ x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1),
      ncU n x ≤ uL.length - lu1 nE W (qv QU (k0 - 1))) := by
  have hsu : (uL.filter fun x => decide (x ≤ n)).Sublist uL := List.filter_sublist
  have hlen' := hsu.length_le
  have hunit : ∀ x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1), x ≠ 0 ∧ x ≤ n ∧
      Nat.Coprime x 6 ∧ (qv QU (k0 - 1) : ℚ) / 2 ^ 32 ≤ rho5 x := by
    intro x hx
    have hxn : x ∈ uns n := (c.hv'.2.2.1 x).1 (List.mem_of_mem_drop hx)
    simp only [uns, mem_filter, mem_Icc] at hxn
    exact ⟨by omega, hxn.1.2, cop6_of hxn.2, c.hd.hR.1 _ _ ((hsu.drop _).subset hx)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
    rw [← tts_cop_eq]
    exact cntT1_ge hnE a1 a3 a4 (c.hd.hW x a1 (by have := c.hn; omega))
  · obtain ⟨a1, a2, a3, a4⟩ := hunit x hx
    have hc1 := cntU1_ge hnE a1 a4 (c.hd.hW x a1 (by have := c.hn; omega)) (W := W)
    rw [uns_cop_eq] at hc1
    have hc2 := hc_add_cop (uns n) x
    have hc3 : ncU n x ≤ hc (uns n) x := hc_mono (erase_subset _ _) x
    have hc4 := card_uns_eq c.hv'
    omega

/-- **TU leaves**: an actual TU strategy at `(k0', R, j, t)`, plus model groups with a demand map. -/
theorem tu_case {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) {nE m M k0 k0' R j t D1 pen : ℕ} (hnE : nE ≤ n)
    (hk0 : k0 ≤ k0') (hk : k0' ≤ Dd n A + Rr n A + 1) (hR : Rr n A ≤ R) (hj : 1 ≤ j) (ht : 1 ≤ t)
    (hm : t + j = m + 1) (hjk : j ≤ k0') (htN : t + R ≤ (n + 3) / 6)
    (hXL : 1 + R ≤ lt1 nE W (qv QU (k0 - 1))) (hD : Dd n A ≤ D1) (hpen : R + t ≤ pen)
    (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true) (hg : goodWm M gs = true) (hmM : m ≤ M)
    (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M) (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 →
      Bnd nE W2 QU QT D1 pen t
        (bmTU ((n + 3) / 6) R k0' j t (lt1 nE W (qv QU (k0 - 1)) - 1 - R)) d g.2.2) :
    Supplies A m := by
  obtain ⟨hLx, -⟩ := c.units (k0 := k0) hnE
  obtain ⟨f1, f2, f3, f4⟩ := c.facts
  set L := lt1 nE W (qv QU (k0 - 1))
  have hex : ∃ x, x ∈ (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1) := by
    refine ⟨((uL.filter fun x => decide (x ≤ n)).drop (k0 - 1)).headD 0, ?_⟩
    have : 0 < ((uL.filter fun x => decide (x ≤ n)).drop (k0 - 1)).length := by
      rw [List.length_drop]; omega
    cases hl : (uL.filter fun x => decide (x ≤ n)).drop (k0 - 1) with
    | nil => rw [hl] at this; simp at this
    | cons y l => simp
  obtain ⟨x0, hx0⟩ := hex
  have hLN : L ≤ (n + 3) / 6 := by
    have := hLx x0 hx0
    rw [← card_tts]; exact this.trans (card_le_card (filter_subset _ _))
  obtain ⟨S, hSt, hrel⟩ := exists_TU c.hv' c.hA c.hcard (r1 := R) (X := L - 1 - R)
    (NCT := (n + 3) / 6 - L) (m := m) (j := j) (t := t) (k0 := k0')
    hk hR hj ht (by omega) hjk htN (by omega)
    (fun x hx => by
      have := hc_add_cop (tts n) x
      have := hLx x (mem_drop_of_le (by omega) hx)
      have := card_tts n
      omega)
  refine Or.inl ⟨S, ?_⟩
  unfold TUStrategy.demands demandTU
  rw [hSt]
  have hb := block_card_le t S.τ
  exact good_generic c.hd hnE List.filter_sublist List.filter_sublist hD (by omega) hrel gs hc hg
    hmM τ hτ hinj hval

/-- **UU / UU0 leaves**. -/
theorem uu_case {nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) {nE m M k0 k0' R j t D1 pen : ℕ} (hnE : nE ≤ n)
    (hk0 : k0 ≤ k0') (hk : k0' ≤ Dd n A + Rr n A + 1) (hR : Rr n A ≤ R) (hj : 2 ≤ j)
    (hm : t + j = m + 1) (hjk : j ≤ k0') (htN : t + R ≤ (n + 3) / 6)
    (hY : 2 + (uL.length - lu1 nE W (qv QU (k0 - 1))) ≤ k0) (hD : Dd n A ≤ D1)
    (hpen : R + t ≤ pen)
    (gs : List (ℕ × ℕ × ℕ)) (hc : contig gs 0 M = true) (hg : goodWm M gs = true) (hmM : m ≤ M)
    (τ : ℕ → ℕ) (hτ : ∀ d < m, τ d < M) (hinj : ∀ d < m, ∀ d' < m, τ d = τ d' → d = d')
    (hval : ∀ d < m, ∀ g ∈ gs, g.1 ≤ τ d → τ d ≤ g.2.1 →
      Bnd nE W2 QU QT D1 pen (uuE t)
        (bmUU ((n + 3) / 6) R k0' j t (k0' - 2 - (uL.length - lu1 nE W (qv QU (k0 - 1))))) d
        g.2.2) :
    Supplies A m := by
  obtain ⟨-, hNC⟩ := c.units (k0 := k0) hnE
  obtain ⟨S, hSt, hrel⟩ := exists_UU c.hv' c.hA c.hcard (r1 := R)
    (Y := k0' - 2 - (uL.length - lu1 nE W (qv QU (k0 - 1))))
    (NCU := uL.length - lu1 nE W (qv QU (k0 - 1))) (m := m) (j := j) (t := t) (k0 := k0')
    hk hR hj hm hjk htN (by omega) (fun x hx => hNC x (mem_drop_of_le (by omega) hx))
  refine Or.inr ⟨S, ?_⟩
  unfold UUStrategy.demands demandUU
  rw [hSt]
  have hb := block_card_le t S.τ
  exact good_generic c.hd hnE List.filter_sublist List.filter_sublist hD (by omega) hrel gs hc hg
    hmM τ hτ hinj hval

--PART3
