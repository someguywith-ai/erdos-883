import Erdos883.CnTab3

/-!
# C(n), agent L8: the goodness test by 16-bit lanes (no per-digit loop)

`goodB3 m l` (L6) walks the `m` digits of the histogram `Σ (m+1)^(min x m)`. Here the histogram is
taken in base `B = 2^16`: `H = Σ_{x ∈ l} B^(min x m)`. Then `P = (|l|·B^m - H)/(B-1)` has lane `v`
equal to `c_v = #{x ∈ l : min x m ≤ v}` (`lanes_P`), and with `V = Σ_v (2^15+v) B^v`,
`G = Σ_v 2^15 B^v`, lane `v` of `V - P` is `2^15 + v - c_v`, whose bit 15 is set iff `c_v ≤ v`.
So one subtraction, one division and one `&&&` replace the `m` digit steps:

`swarGood m H := m < 2^15 ∧ (V - (m·B^m - H)/(B-1)) &&& G = G`.

`leaf3` is `leaf2` (CnCheck2) with this test; `leaf3_sound : leaf3 … = true → leafOK … = true`,
and `chkM3 n C m = true → chkM n C m = true`.
-/

namespace Erdos883
namespace Cn

open Finset Assembly

/-! ## Lane sums -/

/-- `lsum f m = Σ_{v<m} f v · 2^(16 v)`. -/
def lsum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => f 0 + 65536 * lsum (fun v => f (v + 1)) m

theorem lsum_top : ∀ (m : ℕ) (f : ℕ → ℕ), lsum f (m + 1) = lsum f m + f m * 65536 ^ m := by
  intro m
  induction m with
  | zero => intro f; simp [lsum]
  | succ m ih =>
    intro f
    rw [lsum, ih, lsum, Nat.mul_add, pow_succ, ← Nat.mul_assoc, Nat.mul_comm 65536 (f (m + 1)),
      Nat.mul_assoc, Nat.mul_comm 65536 (65536 ^ m)]
    omega

theorem lsum_geom (k : ℕ) : ∀ m, k ≤ m →
    lsum (fun v => if k ≤ v then 1 else 0) m * 65535 + 65536 ^ k = 65536 ^ m := by
  intro m
  induction m with
  | zero => intro h; simp [lsum, show k = 0 by omega]
  | succ m ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · have : ∀ j, j ≤ m + 1 → lsum (fun v => if m + 1 ≤ v then 1 else 0) j = 0 := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj
          rw [lsum_top, ihj (by omega), if_neg (by omega)]; simp
      rw [this _ le_rfl]; simp
    · have := ih (by omega)
      rw [lsum_top, if_pos (by omega), pow_succ, Nat.add_mul, Nat.one_mul]
      generalize 65536 ^ m = X at *
      generalize 65536 ^ k = Y at *
      generalize lsum (fun v => if k ≤ v then 1 else 0) m = L at *
      rw [Nat.add_right_comm, this, show (65536 : ℕ) = 1 + 65535 from rfl, Nat.mul_add,
        Nat.mul_one]

theorem lsum_zero : ∀ m, lsum (fun _ => 0) m = 0 := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => rw [lsum_top, ih]; simp

theorem lsum_add : ∀ (m : ℕ) (f g : ℕ → ℕ),
    lsum (fun v => f v + g v) m = lsum f m + lsum g m := by
  intro m
  induction m with
  | zero => intro f g; rfl
  | succ m ih =>
    intro f g
    simp only [lsum]
    rw [ih (fun v => f (v + 1)) (fun v => g (v + 1))]
    omega

theorem lsum_sub : ∀ (m : ℕ) (f g : ℕ → ℕ), (∀ v < m, g v ≤ f v) →
    lsum g m ≤ lsum f m ∧ lsum f m - lsum g m = lsum (fun v => f v - g v) m := by
  intro m
  induction m with
  | zero => intro f g _; exact ⟨le_rfl, rfl⟩
  | succ m ih =>
    intro f g h
    obtain ⟨h1, h2⟩ := ih (fun v => f (v + 1)) (fun v => g (v + 1)) (fun v hv => h (v + 1) (by omega))
    have h0 := h 0 (by omega)
    simp only [lsum]
    constructor
    · omega
    · rw [← h2]; omega

theorem testBit_lsum : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ v < m, f v < 2 ^ 16) →
    ∀ v < m, ∀ j < 16, (lsum f m).testBit (16 * v + j) = (f v).testBit j := by
  intro m
  induction m with
  | zero => intro f _ v hv; omega
  | succ m ih =>
    intro f hf v hv j hj
    rw [lsum, Nat.add_comm, show (65536 : ℕ) = 2 ^ 16 by norm_num,
      Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    rcases v with _ | v
    · simp [hj]
    · rw [if_neg (by omega), show 16 * (v + 1) + j - 16 = 16 * v + j by omega]
      exact ih (fun w => f (w + 1)) (fun w hw => hf (w + 1) (by omega)) v (by omega) j hj

/-! ## The histogram in lanes -/

def cntLe (l : List ℕ) (m v : ℕ) : ℕ := (l.filter fun x => decide (min x m ≤ v)).length

theorem lanes_P (m : ℕ) : ∀ l : List ℕ,
    lsum (cntLe l m) m * 65535 + hsum0 65536 m l = l.length * 65536 ^ m := by
  intro l
  induction l with
  | nil =>
    have : cntLe [] m = fun _ => 0 := by funext v; rfl
    rw [this, lsum_zero]; simp [hsum0]
  | cons x l ih =>
    have e : cntLe (x :: l) m = fun v => (if min x m ≤ v then 1 else 0) + cntLe l m v := by
      funext v
      unfold cntLe
      by_cases h : min x m ≤ v
      · rw [List.filter_cons_of_pos (by simpa using h)]; simp [h]; omega
      · rw [List.filter_cons_of_neg (by simpa using h)]; simp [h]
    rw [e, lsum_add]
    have g := lsum_geom (min x m) m (Nat.min_le_right _ _)
    simp only [hsum0, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.add_mul, Nat.succ_mul]
    generalize 65536 ^ m = X at *
    generalize 65536 ^ min x m = Y at *
    generalize (List.map (fun x => 65536 ^ min x m) l).sum = Z at *
    generalize lsum (fun v => if min x m ≤ v then 1 else 0) m = L1 at *
    generalize lsum (cntLe l m) m = L2 at *
    rw [Nat.add_add_add_comm, g, ih, Nat.add_comm]

def vC : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.add (vC m) (Nat.mul (Nat.add 32768 m) (Nat.pow 65536 m))

def gC : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.add (gC m) (Nat.mul 32768 (Nat.pow 65536 m))

theorem vC_eq : ∀ m, vC m = lsum (fun v => 32768 + v) m := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => rw [vC, lsum_top, ← ih]; rfl

theorem gC_eq : ∀ m, gC m = lsum (fun _ => 32768) m := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => rw [gC, lsum_top, ← ih]; rfl

def swarGood (m H : ℕ) : Bool :=
  and (Nat.blt m 32768)
    (Nat.beq (Nat.land (Nat.sub (vC m) (Nat.div (Nat.sub (Nat.mul m (Nat.pow 65536 m)) H) 65535))
      (gC m)) (gC m))

theorem goodList_congr {m : ℕ} {f g : ℕ → ℕ} (h : ∀ d, f d = g d) (hf : GoodList m f) :
    GoodList m g := by
  have : f = g := funext h
  subst this; exact hf

theorem swarGood_sound {m : ℕ} {lam : ℕ → ℕ}
    (h : swarGood m (hsum0 65536 m ((List.range m).map lam)) = true) : GoodList m lam := by
  set l := (List.range m).map lam with hl
  have hlen : l.length = m := by simp [hl]
  simp only [swarGood, Bool.and_eq_true, pblt, pbeq, decide_eq_true_eq, psub, pmul, ppow,
    pdiv] at h
  obtain ⟨hm, h⟩ := h
  have hP := lanes_P m l
  rw [hlen] at hP
  have eP : (m * 65536 ^ m - hsum0 65536 m l) / 65535 = lsum (cntLe l m) m := by
    rw [show m * 65536 ^ m - hsum0 65536 m l = lsum (cntLe l m) m * 65535 by omega]
    exact Nat.mul_div_cancel _ (by norm_num)
  have hcle : ∀ v, cntLe l m v ≤ m := fun v => by
    unfold cntLe; rw [← hlen]; exact List.length_filter_le _ _
  rw [eP, vC_eq, (lsum_sub m _ _ (fun v _ => by have := hcle v; omega)).2, gC_eq] at h
  have key : ∀ v < m, cntLe l m v ≤ v := by
    intro v hv
    have hb := congrArg (fun z => Nat.testBit z (16 * v + 15)) h
    simp only [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and] at hb
    have hlt : ∀ w < m, 32768 + w - cntLe l m w < 2 ^ 16 := fun w hw => by norm_num; omega
    rw [testBit_lsum m _ hlt v hv 15 (by norm_num),
      testBit_lsum m _ (fun w _ => by norm_num) v hv 15 (by norm_num)] at hb
    have h15 : Nat.testBit 32768 15 = true := by decide
    rw [h15, Bool.and_true] at hb
    by_contra hc
    have : 32768 + v - cntLe l m v < 2 ^ 15 := by norm_num; omega
    rw [Nat.testBit_lt_two_pow this] at hb
    exact Bool.false_ne_true hb
  intro v
  rw [card_filter_range_eq]
  have hlen' : ((List.range m).filter fun x => decide (lam x ≤ v)).length =
      (l.filter fun x => decide (x ≤ v)).length := by
    rw [hl, List.filter_map, List.length_map]; rfl
  rw [hlen']
  by_cases hv : v < m
  · refine le_trans (le_of_eq ?_) (key v hv)
    unfold cntLe
    congr 1
    apply List.filter_congr
    intro x _
    simp only [decide_eq_decide]
    omega
  · calc _ ≤ l.length := List.length_filter_le _ _
      _ = m := hlen
      _ ≤ v := by omega

/-! ## Leaf and trees -/

def leaf3 (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
    decide (1 ≤ j ∧ j ≤ m ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 1 + r1' + tget tt (k0 - 1) ≤ NT) &&
      swarGood m (loopH (lam2 (n / 2 - n / 6) (n / 2) NT D1' (r1' + t) t ev tt eu et
        (fun i => Nat.blt i t) (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tg tt (k0 - 1)))) 65536 m m 0)
  else
    decide (2 ≤ j ∧ j ≤ m + 1 ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 2 + tget nu (k0 - 1) ≤ k0) &&
      swarGood m (loopH (lam2 (n / 2 - n / 6) (n / 2) NT D1' (r1' + t) (Assembly.uuE t) ev tt eu et
        (isTUU t) (bmUU2 NT r1' k0 j t (k0 - 2 - tg nu (k0 - 1)))) 65536 m m 0)

theorem leaf3_sound {n : ℕ} {uL tL : List ℕ} {ev tt eu nu et : ℕ}
    (hv : Valid n uL tL) (htb : TabsOK n uL tL (tabsOf ev tt eu nu et))
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hcard : f n < A.card)
    {m D0 D1 r0 r1 sh j : ℕ} (hD : D0 ≤ Dd n A ∧ Dd n A ≤ D1) (hr : r0 ≤ Rr n A ∧ Rr n A ≤ r1)
    (h : leaf3 n uL.length ev tt eu nu et m D0 D1 r0 r1 sh j = true) : Supplies A m := by
  have hkc := key_count hA hcard
  have hSlen := S_length hv hA (n := n) (uL := uL) (tL := tL)
  have hSle := S_length_le hv (A := A)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  have hD' : Dd n A ≤ min D1 (uL.length - 1 - r0) := by omega
  have hr' : Rr n A ≤ min r1 ((n + 3) / 6) := by omega
  have hk0 : D0 + r0 + 1 ≤ Dd n A + Rr n A + 1 := by omega
  unfold leaf3 at h
  simp only [loopH_eq, Nat.zero_add] at h
  split_ifs at h with hsh
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj1, hjm, hjk, htN, hX⟩, hgood⟩ := h
    have hgl := swarGood_sound hgood
    obtain ⟨S, hSt, hrel⟩ := exists_TU hv hA hcard (r1 := min r1 ((n + 3) / 6))
      (X := (n + 3) / 6 - 1 - min r1 ((n + 3) / 6) - tget tt (D0 + r0 + 1 - 1))
      (NCT := tget tt (D0 + r0 + 1 - 1)) (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj1 (by omega) (by omega) hjk htN (by omega)
      (fun x hx => (htb.1 _ _ hx).2.1)
    simp only [tg_eq] at hgl
    refine Or.inl ⟨S, _, fun d hd => ?_, goodList_congr (fun d => lam2_eq n _ _ _ ev tt eu nu et _ _ _
      (bmTU_fst _ _ _ _ _ _) (fun i => bmTU2_eq _ _ _ _ _ _ i) d) hgl⟩
    unfold TUStrategy.demands demandTU
    rw [hSt]
    refine modelF_le htb _ _ _ _ hD' ?_ d (hrel d (by omega)) (hrel (d + 1) (by omega))
    have := block_card_le (m + 1 - j) S.τ
    omega
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj2, hjm, hjk, htN, hY⟩, hgood⟩ := h
    have hgl := swarGood_sound hgood
    obtain ⟨S, hSt, hrel⟩ := exists_UU hv hA hcard (r1 := min r1 ((n + 3) / 6))
      (Y := D0 + r0 + 1 - 2 - tget nu (D0 + r0 + 1 - 1))
      (NCU := tget nu (D0 + r0 + 1 - 1)) (m := m) (j := j) (t := m + 1 - j)
      hk0 hr' hj2 (by omega) hjk htN (by omega)
      (fun x hx => (htb.1 _ _ hx).2.2.2)
    simp only [tg_eq] at hgl
    refine Or.inr ⟨S, _, fun d hd => ?_, goodList_congr (fun d => lam2_eq n _ _ _ ev tt eu nu et _ _ _
      (bmUU_fst _ _ _ _ _ _) (fun i => bmUU2_eq _ _ _ _ _ _ i) d) hgl⟩
    unfold UUStrategy.demands demandUU
    rw [hSt]
    refine modelF_le htb _ _ _ _ hD' ?_ d (hrel d (by omega)) (hrel (d + 1) (by omega))
    have := block_card_le (m + 1 - j) S.τ
    omega

def chkT3 (n N ev tt eu nu et : ℕ) (m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (n + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | sh :: j :: rest' =>
        if leaf3 n N ev tt eu nu et m D0 D1 r0 r1 sh j then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkT3 n N ev tt eu nu et m fuel D0 mid r0 r1 rest' with
        | some rest'' => chkT3 n N ev tt eu nu et m fuel (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkT3 n N ev tt eu nu et m fuel D0 D1 r0 mid rest' with
        | some rest'' => chkT3 n N ev tt eu nu et m fuel D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else none

theorem chkT3_sound {n : ℕ} {uL tL : List ℕ} {ev tt eu nu et : ℕ} (hv : Valid n uL tL)
    (htb : TabsOK n uL tL (tabsOf ev tt eu nu et)) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hcard : f n < A.card) (m : ℕ) : ∀ (fuel D0 D1 r0 r1 : ℕ) (l rest : List ℕ),
      chkT3 n uL.length ev tt eu nu et m fuel D0 D1 r0 r1 l = some rest →
      D0 ≤ Dd n A → Dd n A ≤ D1 → r0 ≤ Rr n A → Rr n A ≤ r1 → Supplies A m := by
  intro fuel
  induction fuel with
  | zero => intro D0 D1 r0 r1 l rest h; simp [chkT3] at h
  | succ fuel ih =>
    intro D0 D1 r0 r1 l rest h hD0 hD1 hr0 hr1
    cases l with
    | nil => simp [chkT3] at h
    | cons c rest0 =>
      simp only [chkT3] at h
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
          exact leaf3_sound hv htb hA hcard ⟨hD0, hD1⟩ ⟨hr0, hr1⟩ hl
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

def chkM3 (n : ℕ) (C : Cert) (m : ℕ) : Bool :=
  (chkT3 n C.uL.length C.ev C.tt C.eu C.nu C.et m ((C.trees.getD (m - 1) []).length + 1) 0
    C.uL.length 0 ((n + 3) / 6) (C.trees.getD (m - 1) [])).isSome

theorem supplies_of_chkM3 {n : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true) {m : ℕ}
    (hm : chkM3 n C m = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → Supplies A m := by
  intro A hA hcard
  have hv' := valid_of_validB hv
  have ht : TabsOK n C.uL C.tL (tabsOf C.ev C.tt C.eu C.nu C.et) := tabsOK_of_parts h1 h2 h3 h4 h5
  simp only [chkM3, Option.isSome_iff_exists] at hm
  obtain ⟨rest, hrest⟩ := hm
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n) (uL := C.uL) (tL := C.tL)
  have hSle := S_length_le hv' (A := A)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  exact chkT3_sound hv' ht hA hcard m _ _ _ _ _ _ _ hrest (Nat.zero_le _) (by omega)
    (Nat.zero_le _) hRle

/-- The statement at `n` from the split checks, with the lane-based leaf check. -/
theorem statement_of_parts3 {n : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true)
    (hm : ∀ m, 1 ≤ m → m ≤ n / 6 → chkM3 n C m = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → ∀ m, 1 ≤ m → m ≤ n / 6 →
      HasCycle A (2 * m + 1) :=
  fun A hA hc m hm1 hm2 => hasCycle_of_supplies lemmaGStatement_cn
    (supplies_of_chkM3 hv h1 h2 h3 h4 h5 (hm m hm1 hm2) A hA hc)

/-- The statement at `n` for a single `m` (the new top `m` when `6 ∣ n`). -/
theorem statement_one_m3 {n m : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true)
    (hm : chkM3 n C m = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → HasCycle A (2 * m + 1) :=
  fun A hA hc => hasCycle_of_supplies lemmaGStatement_cn
    (supplies_of_chkM3 hv h1 h2 h3 h4 h5 hm A hA hc)

end Cn
end Erdos883
