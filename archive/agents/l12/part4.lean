/-! ## Cover trees over `(m, D, r)` boxes -/

/-- Tree check. Codes: `0` (box outside the region), `1 kind sh p G` (leaf `leaf4`),
`2 mid` (split `D`), `3 mid` (split `r`), `4 mid` (split `m`). -/
def chkT4 (nL nH N W W2 QU QT : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, _, [] => none
  | fuel + 1, m0, m1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (nH + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | kind :: sh :: p :: G :: rest' =>
        if leaf4 nL nH N W W2 QU QT m0 m1 D0 D1 r0 r1 kind sh p G then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkT4 nL nH N W W2 QU QT fuel m0 m1 D0 mid r0 r1 rest' with
        | some rest'' => chkT4 nL nH N W W2 QU QT fuel m0 m1 (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkT4 nL nH N W W2 QU QT fuel m0 m1 D0 D1 r0 mid rest' with
        | some rest'' => chkT4 nL nH N W W2 QU QT fuel m0 m1 D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else if c = 4 then
      match rest with
      | mid :: rest' =>
        match chkT4 nL nH N W W2 QU QT fuel m0 mid D0 D1 r0 r1 rest' with
        | some rest'' => chkT4 nL nH N W W2 QU QT fuel (mid + 1) m1 D0 D1 r0 r1 rest''
        | none => none
      | _ => none
    else none

theorem chkT4_sound {nL nH n : ℕ} {uL tL : List ℕ} {W W2 QU QT : ℕ} {A : Finset ℕ}
    (c : Ctx nH n uL tL W W2 QU QT A) (hnL : nL ≤ n) :
    ∀ (fuel m0 m1 D0 D1 r0 r1 : ℕ) (l rest : List ℕ),
      chkT4 nL nH uL.length W W2 QU QT fuel m0 m1 D0 D1 r0 r1 l = some rest →
      ∀ m, m0 ≤ m → m ≤ m1 → 6 * m ≤ n →
      D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m := by
  intro fuel
  induction fuel with
  | zero => intro m0 m1 D0 D1 r0 r1 l rest h; simp [chkT4] at h
  | succ fuel ih =>
    intro m0 m1 D0 D1 r0 r1 l rest h m hm0 hm1 hm6 hD0 hD1 hr0 hr1
    cases l with
    | nil => simp [chkT4] at h
    | cons cd rest0 =>
      simp only [chkT4] at h
      split_ifs at h with h0 h0' h1 h2 h3 h4
      · exfalso
        obtain ⟨f1, f2, f3, f4⟩ := c.facts
        omega
      · split at h
        · split_ifs at h with hl
          exact leaf4_sound c hnL hm0 hm1 hm6 ⟨hD0, hD1⟩ ⟨hr0, hr1⟩ hl
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Dd n A ≤ mid
            · exact ih _ _ _ _ _ _ _ _ hl m hm0 hm1 hm6 hD0 hc hr0 hr1
            · exact ih _ _ _ _ _ _ _ _ h m hm0 hm1 hm6 (by omega) hD1 hr0 hr1
          · simp at h
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Rr n A ≤ mid
            · exact ih _ _ _ _ _ _ _ _ hl m hm0 hm1 hm6 hD0 hD1 hr0 hc
            · exact ih _ _ _ _ _ _ _ _ h m hm0 hm1 hm6 hD0 hD1 (by omega) hr1
          · simp at h
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : m ≤ mid
            · exact ih _ _ _ _ _ _ _ _ hl m hm0 hc hm6 hD0 hD1 hr0 hr1
            · exact ih _ _ _ _ _ _ _ _ h m (by omega) hm1 hm6 hD0 hD1 hr0 hr1
          · simp at h
        · simp at h

/-! ## Certificates: theorem-level boxes and the statement -/

/-- Check of a subtree covering the box `[m0,m1] × [D0,D1] × [r0,r1]`. -/
def chkBox4 (nL nH : ℕ) (C : CertP) (m0 m1 D0 D1 r0 r1 : ℕ) (l : List ℕ) : Bool :=
  (chkT4 nL nH C.uL.length C.W C.W2 C.QU C.QT (l.length + 1) m0 m1 D0 D1 r0 r1 l).isSome

/-- The box `[m0,m1] × [D0,D1] × [r0,r1]` is handled for every `n ∈ [nL, nH]`. -/
def BoxOK4 (nL nH : ℕ) (m0 m1 D0 D1 r0 r1 : ℕ) : Prop :=
  ∀ n, nL ≤ n → n ≤ nH → ∀ m, m0 ≤ m → m ≤ m1 → 6 * m ≤ n →
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
    D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m

theorem boxOK4_of_chk {nL nH : ℕ} {C : CertP} (hb : baseP nH C = true) {m0 m1 D0 D1 r0 r1 : ℕ}
    {l : List ℕ} (h : chkBox4 nL nH C m0 m1 D0 D1 r0 r1 l = true) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard h1 h2 h3 h4
  simp only [chkBox4, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  exact chkT4_sound ⟨dataOK_of_baseP hb, hnH, hA, hcard⟩ hnL _ _ _ _ _ _ _ _ _ hrest m hm0 hm1
    hm6 h1 h2 h3 h4

theorem boxOK4_splitD {nL nH m0 m1 D0 D1 r0 r1 : ℕ} (c : ℕ)
    (h1 : BoxOK4 nL nH m0 m1 D0 c r0 r1) (h2 : BoxOK4 nL nH m0 m1 (c + 1) D1 r0 r1) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : Dd n A ≤ c
  · exact h1 n hnL hnH m hm0 hm1 hm6 A hA hcard a1 hc a3 a4
  · exact h2 n hnL hnH m hm0 hm1 hm6 A hA hcard (by omega) a2 a3 a4

theorem boxOK4_splitR {nL nH m0 m1 D0 D1 r0 r1 : ℕ} (c : ℕ)
    (h1 : BoxOK4 nL nH m0 m1 D0 D1 r0 c) (h2 : BoxOK4 nL nH m0 m1 D0 D1 (c + 1) r1) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : Rr n A ≤ c
  · exact h1 n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 hc
  · exact h2 n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 (by omega) a4

theorem boxOK4_splitM {nL nH m0 m1 D0 D1 r0 r1 : ℕ} (c : ℕ)
    (h1 : BoxOK4 nL nH m0 c D0 D1 r0 r1) (h2 : BoxOK4 nL nH (c + 1) m1 D0 D1 r0 r1) :
    BoxOK4 nL nH m0 m1 D0 D1 r0 r1 := by
  intro n hnL hnH m hm0 hm1 hm6 A hA hcard a1 a2 a3 a4
  by_cases hc : m ≤ c
  · exact h1 n hnL hnH m hm0 hc hm6 A hA hcard a1 a2 a3 a4
  · exact h2 n hnL hnH m (by omega) hm1 hm6 A hA hcard a1 a2 a3 a4

/-- **The statement on an interval** from the full box `[1, nH/6] × [0, N] × [0, NT]`. -/
theorem statement_of_boxOK4 {nL nH : ℕ} {C : CertP} (hb : baseP nH C = true)
    (h : BoxOK4 nL nH 1 (nH / 6) 0 C.uL.length 0 ((nH + 3) / 6)) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  intro n hnL hnH A hA hcard m hm1 hm2
  obtain ⟨f1, f2, f3, f4⟩ := Ctx.facts (⟨dataOK_of_baseP hb, hnH, hA, hcard⟩ :
    Ctx nH n C.uL C.tL C.W C.W2 C.QU C.QT A)
  have hmH : m ≤ nH / 6 := le_trans hm2 (Nat.div_le_div_right hnH)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (h n hnL hnH m hm1 hmH (by omega) A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _)
      (by omega))

/-- An `m`-range version (to combine with other checkers, e.g. a single top `m`). -/
theorem statement_of_boxOK4_m {nL nH m0 m1 : ℕ} {C : CertP} (hb : baseP nH C = true)
    (h : BoxOK4 nL nH m0 m1 0 C.uL.length 0 ((nH + 3) / 6)) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, m0 ≤ m → m ≤ m1 → 6 * m ≤ n → HasCycle A (2 * m + 1) := by
  intro n hnL hnH A hA hcard m hm1 hm2 hm6
  obtain ⟨f1, f2, f3, f4⟩ := Ctx.facts (⟨dataOK_of_baseP hb, hnH, hA, hcard⟩ :
    Ctx nH n C.uL C.tL C.W C.W2 C.QU C.QT A)
  exact hasCycle_of_supplies lemmaGStatement_cn
    (h n hnL hnH m hm1 hm2 hm6 A hA hcard (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega))

/-- **Soundness of the whole checker** (base data + one tree): the statement on `[nL, nH]`. -/
def cnCheck4 (nL nH : ℕ) (C : CertP) (l : List ℕ) : Bool :=
  baseP nH C && chkBox4 nL nH C 1 (nH / 6) 0 C.uL.length 0 ((nH + 3) / 6) l

theorem cnCheck4_sound {nL nH : ℕ} {C : CertP} {l : List ℕ} (h : cnCheck4 nL nH C l = true) :
    ∀ n, nL ≤ n → n ≤ nH → ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card →
      ∀ m, 1 ≤ m → m ≤ n / 6 → HasCycle A (2 * m + 1) := by
  simp only [cnCheck4, Bool.and_eq_true] at h
  exact statement_of_boxOK4 h.1 (boxOK4_of_chk h.1 h.2)
