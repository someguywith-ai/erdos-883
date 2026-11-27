import Erdos883.CnShapes

/-!
# C(n), agent L6: the computable checker and its soundness

`cnCheck n C` (with a certificate `C`: rank lists, suffix-maximum tables, and one cover tree per
`m`) checks a conservative variant of P2's mode-E criterion: separable pool bounds, single-`m`
boxes in `(D, r)`, families A/B only (no family C, no coarse grouping), shapes TU and UU/UU0.

`cnCheck_sound : cnCheck n C = true → ∀ A ⊆ [1,n], f n < |A| → ∀ m, 1 ≤ m → m ≤ n/6 → Supplies A m`.
-/

namespace Erdos883
namespace Cn

open Finset Assembly

/-! ## Leaves -/

/-- Check of one leaf box `[D0,D1] × [r0,r1]` (fixed `m`) with option `(sh, j)`:
`sh = 0` is TU, otherwise UU (UU0 when `j = m + 1`). `N` = number of units. -/
def leafOK (n N : ℕ) (tb : Tabs) (m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
    decide (1 ≤ j ∧ j ≤ m ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 1 + r1' + tb.tt (k0 - 1) ≤ NT) &&
      goodB3 m ((List.range m).map (modelF n tb D1' (r1' + t) t
        (bmTU NT r1' k0 j t (NT - 1 - r1' - tb.tt (k0 - 1)))))
  else
    decide (2 ≤ j ∧ j ≤ m + 1 ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 2 + tb.nu (k0 - 1) ≤ k0) &&
      goodB3 m ((List.range m).map (modelF n tb D1' (r1' + t) (uuE t)
        (bmUU NT r1' k0 j t (k0 - 2 - tb.nu (k0 - 1)))))

theorem block_card_le (t : ℕ) (τ : ℕ → ℕ) : (block t τ).card ≤ t := by
  unfold block; exact card_image_le.trans (by simp)

theorem leafOK_sound {n : ℕ} {uL tL : List ℕ} {tb : Tabs} (hv : Valid n uL tL)
    (htb : TabsOK n uL tL tb) {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card)
    {m D0 D1 r0 r1 sh j : ℕ} (hD : D0 ≤ Dd n A ∧ Dd n A ≤ D1) (hr : r0 ≤ Rr n A ∧ Rr n A ≤ r1)
    (h : leafOK n uL.length tb m D0 D1 r0 r1 sh j = true) : Supplies A m := by
  have hkc := key_count hA hcard
  have hSlen := S_length hv hA (n := n) (uL := uL) (tL := tL)
  have hSle := S_length_le hv (A := A)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hD' : Dd n A ≤ min D1 (uL.length - 1 - r0) := by omega
  have hr' : Rr n A ≤ min r1 ((n + 3) / 6) := by omega
  have hk0 : D0 + r0 + 1 ≤ Dd n A + Rr n A + 1 := by omega
  unfold leafOK at h
  simp only at h
  split_ifs at h with hsh
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj1, hjm, hjk, htN, hX⟩, hgood⟩ := h
    obtain ⟨S, hSt, hrel⟩ := exists_TU hv hA hcard (r1 := min r1 ((n + 3) / 6))
      (X := (n + 3) / 6 - 1 - min r1 ((n + 3) / 6) - tb.tt (D0 + r0 + 1 - 1))
      (NCT := tb.tt (D0 + r0 + 1 - 1)) (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj1 (by omega) (by omega) hjk htN (by omega)
      (fun x hx => (htb.1 _ _ hx).2.1)
    refine Or.inl ⟨S, _, fun d hd => ?_, goodList_of_goodB3 hgood⟩
    unfold TUStrategy.demands demandTU
    rw [hSt]
    refine modelF_le htb _ _ _ _ hD' ?_ d (hrel d (by omega)) (hrel (d + 1) (by omega))
    have := block_card_le (m + 1 - j) S.τ
    omega
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj2, hjm, hjk, htN, hY⟩, hgood⟩ := h
    obtain ⟨S, hSt, hrel⟩ := exists_UU hv hA hcard (r1 := min r1 ((n + 3) / 6))
      (Y := D0 + r0 + 1 - 2 - tb.nu (D0 + r0 + 1 - 1))
      (NCU := tb.nu (D0 + r0 + 1 - 1)) (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj2 (by omega) hjk htN (by omega)
      (fun x hx => (htb.1 _ _ hx).2.2.2)
    refine Or.inr ⟨S, _, fun d hd => ?_, goodList_of_goodB3 hgood⟩
    unfold UUStrategy.demands demandUU
    rw [hSt]
    refine modelF_le htb _ _ _ _ hD' ?_ d (hrel d (by omega)) (hrel (d + 1) (by omega))
    have := block_card_le (m + 1 - j) S.τ
    omega

/-! ## Cover trees

A tree is serialized in prefix order as a list of naturals:
`0` = infeasible box, `1 sh j` = leaf with option `(sh, j)`, `2 c L R` = split `D ≤ c` / `D > c`,
`3 c L R` = split `r ≤ c` / `r > c`. -/

def chkT (n N : ℕ) (tb : Tabs) (m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (n + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | sh :: j :: rest' => if leafOK n N tb m D0 D1 r0 r1 sh j then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkT n N tb m fuel D0 mid r0 r1 rest' with
        | some rest'' => chkT n N tb m fuel (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkT n N tb m fuel D0 D1 r0 mid rest' with
        | some rest'' => chkT n N tb m fuel D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else none

theorem chkT_sound {n : ℕ} {uL tL : List ℕ} {tb : Tabs} (hv : Valid n uL tL)
    (htb : TabsOK n uL tL tb) {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card)
    (m : ℕ) : ∀ (fuel D0 D1 r0 r1 : ℕ) (l rest : List ℕ),
      chkT n uL.length tb m fuel D0 D1 r0 r1 l = some rest →
      D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m := by
  intro fuel
  induction fuel with
  | zero => intro D0 D1 r0 r1 l rest h; simp [chkT] at h
  | succ fuel ih =>
    intro D0 D1 r0 r1 l rest h hD0 hD1 hr0 hr1
    cases l with
    | nil => simp [chkT] at h
    | cons c rest0 =>
      simp only [chkT] at h
      split_ifs at h with h0 h0' h1 h2 h3
      · exfalso
        have hkc := key_count hA hcard
        have hSlen := S_length hv hA (n := n) (uL := uL) (tL := tL)
        have hSle := S_length_le hv (A := A)
        have hRle : Rr n A ≤ (n + 3) / 6 := by
          rw [← card_tts]; exact card_le_card sdiff_subset
        omega
      · split at h
        · split_ifs at h with hl
          exact leafOK_sound hv htb hA hcard ⟨hD0, hD1⟩ ⟨hr0, hr1⟩ hl
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Dd n A ≤ mid
            · exact ih _ _ _ _ _ _ hl hD0 hc hr0 hr1
            · exact ih _ _ _ _ _ _ h (by omega) hD1 hr0 hr1
          · simp at h
        · simp at h
      · split at h
        · rename_i mid rest'
          split at h
          · rename_i rest'' hl
            by_cases hc : Rr n A ≤ mid
            · exact ih _ _ _ _ _ _ hl hD0 hD1 hr0 hc
            · exact ih _ _ _ _ _ _ h hD0 hD1 (by omega) hr1
          · simp at h
        · simp at h

/-! ## Tables -/

/-- `T` dominates `h` along `l` and is antitone. -/
def checkSuf (h : ℕ → ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l, a :: T => decide (h x ≤ a) && decide (T.headD 0 ≤ a) && checkSuf h l T

theorem checkSuf_sound (h : ℕ → ℕ) : ∀ (l T : List ℕ), checkSuf h l T = true →
    ∀ a x, x ∈ l.drop a → h x ≤ T.getD a 0 := by
  intro l
  induction l with
  | nil => intro T _ a x hx; simp at hx
  | cons y l ih =>
    intro T hT a x hx
    cases T with
    | nil => simp [checkSuf] at hT
    | cons b T =>
      simp only [checkSuf, Bool.and_eq_true, decide_eq_true_eq] at hT
      obtain ⟨⟨h1, h2⟩, h3⟩ := hT
      cases a with
      | zero =>
        simp only [List.drop_zero, List.mem_cons] at hx
        simp only [List.getD_cons_zero]
        rcases hx with rfl | hx
        · exact h1
        · have := ih T h3 0 x (by simpa using hx)
          have e : T.getD 0 0 = T.headD 0 := by cases T <;> rfl
          omega
      | succ a =>
        simp only [List.drop_succ_cons] at hx
        simp only [List.getD_cons_succ]
        exact ih T h3 a x hx


/-! ### Braun trees for `O(log N)` table lookups -/

inductive BT where
  | nil : BT
  | node : BT → ℕ → BT → BT

def BT.get : BT → ℕ → ℕ
  | .nil, _ => 0
  | .node l v r, i => if i = 0 then v else if i % 2 = 1 then l.get (i / 2) else r.get (i / 2 - 1)

/-- Tables packed into one natural number, 16 bits per entry (lookups are a few GMP operations;
no correctness of the packing is needed, `checkSufB` checks the unpacked values directly). -/
def tget (T i : ℕ) : ℕ := T / 2 ^ (16 * i) % 65536

/-- `bt` dominates `h` along `l` (positions `i, i+1, …`) and is antitone there. -/
def checkSufB (h : ℕ → ℕ) (bt : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, i => decide (h x ≤ bt i) && decide (bt (i + 1) ≤ bt i) &&
      checkSufB h bt l (i + 1)

theorem checkSufB_sound (h : ℕ → ℕ) (bt : ℕ → ℕ) : ∀ (l : List ℕ) (i : ℕ), checkSufB h bt l i = true →
    ∀ a x, x ∈ l.drop a → h x ≤ bt (i + a) := by
  intro l
  induction l with
  | nil => intro i _ a x hx; simp at hx
  | cons y l ih =>
    intro i hT a x hx
    simp only [checkSufB, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨h1, h2⟩, h3⟩ := hT
    cases a with
    | zero =>
      simp only [List.drop_zero, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using h1
      · have := ih (i + 1) h3 0 x (by simpa using hx)
        simp only [Nat.add_zero] at this ⊢
        omega
    | succ a =>
      simp only [List.drop_succ_cons] at hx
      have := ih (i + 1) h3 a x hx
      rw [show i + (a + 1) = i + 1 + a by omega]
      exact this

/-- List-computed `hc` over the class `p`. -/
def hcL (n : ℕ) (p : ℕ → Bool) (x : ℕ) : ℕ :=
  ((List.range' 1 n).filter fun y => p y && !(Nat.gcd x y == 1)).length

theorem hcL_eq (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    hc ((Icc 1 n).filter P) x = hcL n (fun y => decide (P y)) x := by
  unfold hc hcL
  rw [filter_filter, card_filter_Icc_eq]
  congr 1

def pEv (y : ℕ) : Bool := y % 2 == 0
def pT (y : ℕ) : Bool := y % 6 == 3
def pE (y : ℕ) : Bool := y % 6 == 2 || y % 6 == 4
def pU (y : ℕ) : Bool := y % 6 == 1 || y % 6 == 5

theorem hcL_evs (n x : ℕ) : hc (evs n) x = hcL n pEv x := by
  unfold evs; rw [hcL_eq]; rfl
theorem hcL_tts (n x : ℕ) : hc (tts n) x = hcL n pT x := by
  unfold tts; rw [hcL_eq]; rfl
theorem hcL_ens (n x : ℕ) : hc (ens n) x = hcL n pE x := by
  unfold ens; rw [hcL_eq]; rfl

/-- Other units non-coprime to `x`. -/
def ncUL (n x : ℕ) : ℕ :=
  ((List.range' 1 n).filter fun y =>
    decide ((y % 6 = 1 ∨ y % 6 = 5) ∧ y ≠ x ∧ ¬ Nat.Coprime x y)).length

theorem ncUL_eq (n x : ℕ) : ncU n x = ncUL n x := by
  unfold ncU ncUL hc
  have : ((uns n).erase x).filter (fun y => ¬ Nat.Coprime x y) =
      (Icc 1 n).filter (fun y => (y % 6 = 1 ∨ y % 6 = 5) ∧ y ≠ x ∧ ¬ Nat.Coprime x y) := by
    ext y; simp only [uns, mem_filter, mem_erase]; tauto
  rw [this, card_filter_Icc_eq]


/-! ### Faster table computations: scan only the relevant residue classes -/

def cntNC (L : List ℕ) (x : ℕ) : ℕ := (L.filter fun y => !(Nat.gcd x y == 1)).length

def lEv (n : ℕ) : List ℕ := List.range' 2 (n / 2) 2
def lT (n : ℕ) : List ℕ := List.range' 3 ((n + 3) / 6) 6
def lE (n : ℕ) : List ℕ := List.range' 2 ((n + 4) / 6) 6 ++ List.range' 4 ((n + 2) / 6) 6
def lU (n : ℕ) : List ℕ := List.range' 1 ((n + 5) / 6) 6 ++ List.range' 5 ((n + 1) / 6) 6
def ncL (n x : ℕ) : ℕ := cntNC ((lU n).filter fun y => !(y == x)) x

theorem hc_of_list {L : List ℕ} (hnd : L.Nodup) {C : Finset ℕ} (hC : ∀ y, y ∈ C ↔ y ∈ L)
    (x : ℕ) : hc C x = cntNC L x := by
  unfold hc cntNC
  have hnd' : (L.filter fun y => !(Nat.gcd x y == 1)).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd']
  congr 1
  ext y
  simp only [mem_filter, List.mem_toFinset, List.mem_filter, hC, Nat.coprime_iff_gcd_eq_one]
  simp

theorem mem_range'_iff {y s c k : ℕ} (hk : 0 < k) :
    y ∈ List.range' s c k ↔ s ≤ y ∧ y < s + k * c ∧ (y - s) % k = 0 := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨by omega, ?_, ?_⟩
    · have : k * i < k * c := Nat.mul_lt_mul_of_pos_left hi hk
      omega
    · simp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(y - s) / k, ?_, ?_⟩
    · have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h3)
      by_contra hc
      push Not at hc
      have : k * c ≤ k * ((y - s) / k) := Nat.mul_le_mul_left k hc
      rw [Nat.mul_comm k ((y - s) / k)] at this
      omega
    · have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h3)
      rw [Nat.mul_comm] at this
      omega

theorem mem_lEv (n y : ℕ) : y ∈ evs n ↔ y ∈ lEv n := by
  rw [lEv, mem_range'_iff (by norm_num)]; simp only [evs, mem_filter, mem_Icc]; omega
theorem mem_lT (n y : ℕ) : y ∈ tts n ↔ y ∈ lT n := by
  rw [lT, mem_range'_iff (by norm_num)]; simp only [tts, mem_filter, mem_Icc]; omega
theorem mem_lE (n y : ℕ) : y ∈ ens n ↔ y ∈ lE n := by
  rw [lE, List.mem_append, mem_range'_iff (by norm_num), mem_range'_iff (by norm_num)]
  simp only [ens, mem_filter, mem_Icc]; omega
theorem mem_lU (n y : ℕ) : y ∈ uns n ↔ y ∈ lU n := by
  rw [lU, List.mem_append, mem_range'_iff (by norm_num), mem_range'_iff (by norm_num)]
  simp only [uns, mem_filter, mem_Icc]; omega

theorem nodup_range'_k (s c k : ℕ) (hk : 0 < k) : (List.range' s c k).Nodup :=
  List.nodup_range' k hk

theorem nodup_app2 (a b c d : ℕ) (hab : a % 6 ≠ b % 6) (ha : a < 6) (hb : b < 6) :
    (List.range' a c 6 ++ List.range' b d 6).Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_range'_k _ _ _ (by norm_num), nodup_range'_k _ _ _ (by norm_num), ?_⟩
  intro y hy z hz
  rw [mem_range'_iff (by norm_num)] at hy hz
  omega

theorem hc_evs_eq (n x : ℕ) : hc (evs n) x = cntNC (lEv n) x :=
  hc_of_list (nodup_range'_k _ _ _ (by norm_num)) (mem_lEv n) x
theorem hc_tts_eq (n x : ℕ) : hc (tts n) x = cntNC (lT n) x :=
  hc_of_list (nodup_range'_k _ _ _ (by norm_num)) (mem_lT n) x
theorem hc_ens_eq (n x : ℕ) : hc (ens n) x = cntNC (lE n) x :=
  hc_of_list (nodup_app2 2 4 _ _ (by norm_num) (by norm_num) (by norm_num)) (mem_lE n) x
theorem ncU_eq_ncL (n x : ℕ) : ncU n x = ncL n x := by
  unfold ncU ncL
  refine hc_of_list ((nodup_app2 1 5 _ _ (by norm_num) (by norm_num) (by norm_num)).filter _) ?_ x
  intro y
  have := mem_lU n y
  rw [mem_erase, List.mem_filter, this]
  simp [and_comm, lU]

/-! ## Rank lists -/

def validB (n : ℕ) (uL tL : List ℕ) : Bool :=
  decide uL.Nodup && decide tL.Nodup &&
    uL.all (fun x => decide (1 ≤ x ∧ x ≤ n) && pU x) &&
    tL.all (fun x => decide (1 ≤ x ∧ x ≤ n) && pT x) &&
    decide (((List.range' 1 n).filter pU).length ≤ uL.length) &&
    decide (((List.range' 1 n).filter pT).length ≤ tL.length)

theorem valid_of_validB {n : ℕ} {uL tL : List ℕ} (h : validB n uL tL = true) : Valid n uL tL := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hu, ht⟩, hU⟩, hT⟩, hcU⟩, hcT⟩ := h
  have key : ∀ (L : List ℕ) (C : Finset ℕ), L.Nodup → (∀ x ∈ L, x ∈ C) → C.card ≤ L.length →
      ∀ x, x ∈ L ↔ x ∈ C := by
    intro L C hnd hsub hc x
    have hs : L.toFinset ⊆ C := fun y hy => hsub y (List.mem_toFinset.1 hy)
    have heq := Finset.eq_of_subset_of_card_le hs (by rw [List.toFinset_card_of_nodup hnd]; exact hc)
    rw [← heq, List.mem_toFinset]
  refine ⟨hu, ht, key uL (uns n) hu ?_ ?_, key tL (tts n) ht ?_ ?_⟩
  · intro x hx
    have := hU x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, pU] at this
    simp only [uns, mem_filter, mem_Icc]
    refine ⟨this.1, ?_⟩
    simpa using this.2
  · unfold uns; rw [card_filter_Icc_eq]
    refine le_of_eq_of_le ?_ hcU
    congr 1
  · intro x hx
    have := hT x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, pT] at this
    simp only [tts, mem_filter, mem_Icc]
    refine ⟨this.1, ?_⟩
    simpa using this.2
  · unfold tts; rw [card_filter_Icc_eq]
    refine le_of_eq_of_le ?_ hcT
    congr 1

/-! ## The checker -/

/-- Certificate: rank lists, the five suffix-maximum tables, and the cover trees for
`m = 1, 2, …`. -/
structure Cert where
  uL : List ℕ
  tL : List ℕ
  ev : ℕ
  tt : ℕ
  eu : ℕ
  nu : ℕ
  et : ℕ
  trees : List (List ℕ)

def Cert.tabs (C : Cert) : Tabs :=
  ⟨tget C.ev, tget C.tt, tget C.eu, tget C.nu, tget C.et⟩

def tabsB (n : ℕ) (C : Cert) : Bool :=
  checkSufB (hcL n pEv) (tget C.ev) C.uL 0 && checkSufB (hcL n pT) (tget C.tt) C.uL 0 &&
    checkSufB (hcL n pE) (tget C.eu) C.uL 0 && checkSufB (ncUL n) (tget C.nu) C.uL 0 &&
    checkSufB (hcL n pE) (tget C.et) C.tL 0

theorem tabsOK_of_tabsB {n : ℕ} {C : Cert} (h : tabsB n C = true) :
    TabsOK n C.uL C.tL C.tabs := by
  simp only [tabsB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun a x hx => ⟨?_, ?_, ?_, ?_⟩, fun a x hx => ?_⟩
  · rw [hcL_evs]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h1 a x hx
  · rw [hcL_tts]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h2 a x hx
  · rw [hcL_ens]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h3 a x hx
  · rw [ncUL_eq]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h4 a x hx
  · rw [hcL_ens]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h5 a x hx

/-- Trees for `m = m0, m0+1, …` (one per `m`). -/
def treesB (n N : ℕ) (tb : Tabs) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | m0, l :: ls =>
    (chkT n N tb m0 (l.length + 1) 0 N 0 ((n + 3) / 6) l).isSome && treesB n N tb (m0 + 1) ls

theorem treesB_sound {n : ℕ} {uL tL : List ℕ} {tb : Tabs} (hv : Valid n uL tL)
    (htb : TabsOK n uL tL tb) {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card) :
    ∀ (ls : List (List ℕ)) (m0 : ℕ), treesB n uL.length tb m0 ls = true →
      ∀ m, m0 ≤ m → m < m0 + ls.length → Supplies A m := by
  intro ls
  induction ls with
  | nil => intro m0 _ m h1 h2; simp at h2; omega
  | cons l ls ih =>
    intro m0 h m h1 h2
    simp only [treesB, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨rest, hrest⟩, h⟩ := h
    by_cases hm : m = m0
    · subst hm
      have hkc := key_count hA hcard
      have hSlen := S_length hv hA (n := n) (uL := uL) (tL := tL)
      have hSle := S_length_le hv (A := A)
      have hRle : Rr n A ≤ (n + 3) / 6 := by
        rw [← card_tts]; exact card_le_card sdiff_subset
      exact chkT_sound hv htb hA hcard m _ _ _ _ _ _ _ hrest (Nat.zero_le _) (by omega)
        (Nat.zero_le _) hRle
    · exact ih (m0 + 1) h m (by omega) (by simp at h2; omega)

/-- **The checker.** -/
def cnCheck (n : ℕ) (C : Cert) : Bool :=
  validB n C.uL C.tL && tabsB n C && decide (n / 6 ≤ C.trees.length) &&
    treesB n C.uL.length C.tabs 1 C.trees

/-- **Soundness of the checker.** -/
theorem cnCheck_sound {n : ℕ} {C : Cert} (h : cnCheck n C = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n / 6 → Supplies A m := by
  intro A hA hcard m hm1 hm2
  simp only [cnCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, ht⟩, hlen⟩, htr⟩ := h
  exact treesB_sound (valid_of_validB hv) (tabsOK_of_tabsB ht) hA hcard C.trees 1 htr m hm1
    (by omega)

/-- The statement at `n` from a passing certificate. -/
theorem statement_of_cnCheck {n : ℕ} {C : Cert} (h : cnCheck n C = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n / 6 →
      HasCycle A (2 * m + 1) :=
  fun A hA hc m hm1 hm2 =>
    hasCycle_of_supplies lemmaGStatement_cn (cnCheck_sound h A hA hc m hm1 hm2)

/-! ## Split form (one kernel check per `m`, to bound kernel memory) -/

def baseB (n : ℕ) (C : Cert) : Bool := validB n C.uL C.tL && tabsB n C

def chkM (n : ℕ) (C : Cert) (m : ℕ) : Bool :=
  (chkT n C.uL.length C.tabs m ((C.trees.getD (m - 1) []).length + 1) 0 C.uL.length 0
    ((n + 3) / 6) (C.trees.getD (m - 1) [])).isSome

theorem supplies_of_parts {n : ℕ} {C : Cert} (hb : baseB n C = true)
    (hm : ∀ m, 1 ≤ m → m ≤ n / 6 → chkM n C m = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n / 6 → Supplies A m := by
  intro A hA hcard m hm1 hm2
  simp only [baseB, Bool.and_eq_true] at hb
  have hv := valid_of_validB hb.1
  have ht := tabsOK_of_tabsB hb.2
  have h := hm m hm1 hm2
  simp only [chkM, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  have hkc := key_count hA hcard
  have hSlen := S_length hv hA (n := n) (uL := C.uL) (tL := C.tL)
  have hSle := S_length_le hv (A := A)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  exact chkT_sound hv ht hA hcard m _ _ _ _ _ _ _ hrest (Nat.zero_le _) (by omega)
    (Nat.zero_le _) hRle

/-- The statement at `n` from the split checks. -/
theorem statement_of_parts {n : ℕ} {C : Cert} (hb : baseB n C = true)
    (hm : ∀ m, 1 ≤ m → m ≤ n / 6 → chkM n C m = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n / 6 →
      HasCycle A (2 * m + 1) :=
  fun A hA hc m hm1 hm2 =>
    hasCycle_of_supplies lemmaGStatement_cn (supplies_of_parts hb hm A hA hc m hm1 hm2)

def tabsB2 (n : ℕ) (C : Cert) : Bool :=
  checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 && checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 &&
    checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 && checkSufB (ncL n) (tget C.nu) C.uL 0 &&
    checkSufB (cntNC (lE n)) (tget C.et) C.tL 0

theorem tabsOK_of_parts {n : ℕ} {C : Cert}
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true) :
    TabsOK n C.uL C.tL C.tabs := by
  refine ⟨fun a x hx => ⟨?_, ?_, ?_, ?_⟩, fun a x hx => ?_⟩
  · rw [hc_evs_eq]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h1 a x hx
  · rw [hc_tts_eq]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h2 a x hx
  · rw [hc_ens_eq]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h3 a x hx
  · rw [ncU_eq_ncL]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h4 a x hx
  · rw [hc_ens_eq]; simpa [Cert.tabs] using checkSufB_sound _ _ _ _ h5 a x hx


/-- Split checks with the faster tables, one kernel check per table and per `m`. -/
theorem statement_of_parts2 {n : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true)
    (hm : ∀ m, 1 ≤ m → m ≤ n / 6 → chkM n C m = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n / 6 →
      HasCycle A (2 * m + 1) := by
  intro A hA hcard m hm1 hm2
  have hv' := valid_of_validB hv
  have ht := tabsOK_of_parts h1 h2 h3 h4 h5
  have h := hm m hm1 hm2
  simp only [chkM, Option.isSome_iff_exists] at h
  obtain ⟨rest, hrest⟩ := h
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n) (uL := C.uL) (tL := C.tL)
  have hSle := S_length_le hv' (A := A)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  exact hasCycle_of_supplies lemmaGStatement_cn
    (chkT_sound hv' ht hA hcard m _ _ _ _ _ _ _ hrest (Nat.zero_le _) (by omega)
      (Nat.zero_le _) hRle)

end Cn
end Erdos883
