import Erdos883.CnTop

/-!
# C(n), agent L8: a faster kernel evaluation of L6's checker

Same criterion and same certificate format as `CnCheck` (L6). Only the *evaluation* changes:
the leaf check is rewritten with `Nat` primitives (`Nat.ble`, `Nat.sub`, `cond`, shifts), one
fused loop builds the big-number histogram (no `List.range`/`List.map`), and the tables are read
with `Nat.shiftRight`/`Nat.land`. Each new function is proved *equal* to L6's:

* `leaf2_eq : leaf2 … = leafOK …`
* `chkT2_eq : chkT2 … = chkT …`
* `chkM2_eq : chkM2 n C m = chkM n C m`

so a certificate can prove `chkM n C m = true` from the cheaper kernel check
`chkM2 n C m = true` (`chkM_of_chkM2`). Measured: about 3× faster per leaf.
-/

namespace Erdos883
namespace Cn

open Finset Assembly

/-! ## Table lookup -/

def tg (T i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 16 i)) 65535

theorem tg_eq (T i : ℕ) : tg T i = tget T i := by
  unfold tg tget
  have h1 : Nat.shiftRight T (Nat.mul 16 i) = T / 2 ^ (16 * i) := Nat.shiftRight_eq_div_pow T _
  have h2 : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [h1, h2]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

/-! ## Normalization of primitives -/

theorem pbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  apply Bool.eq_iff_iff.2; rw [Nat.beq_eq]; simp
theorem pblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.2; rw [Nat.blt_eq]; simp
theorem pble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.2; rw [Nat.ble_eq]; simp
theorem psub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem padd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem pmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem pdiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem pmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem ppow (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-! ## Descriptors -/

def ilIdx2 (L k : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod k 2) 0) (Nat.sub (Nat.sub L 1) (Nat.div k 2)) (Nat.div k 2)

theorem ilIdx2_eq (L k : ℕ) : ilIdx2 L k = ilIdx L k := by
  unfold ilIdx2 ilIdx
  simp only [pbeq, psub, pdiv, pmod, Bool.cond_eq_ite, decide_eq_true_eq]

def bmTU2 (NT r1 k0 j t X : ℕ) (i : ℕ) : ℕ :=
  cond (Nat.blt i t)
    (cond (Nat.beq i 0) X (Nat.add (Nat.sub (Nat.sub NT r1) t) (ilIdx2 (Nat.sub t 1) (Nat.sub i 1))))
    (Nat.add (Nat.sub k0 j) (ilIdx2 j (Nat.sub (Nat.sub j 1) (Nat.sub i t))))

theorem bmTU2_eq (NT r1 k0 j t X i : ℕ) : bmTU2 NT r1 k0 j t X i = (bmTU NT r1 k0 j t X i).2 := by
  unfold bmTU2 bmTU
  simp only [pbeq, pblt, psub, padd, ilIdx2_eq, Bool.cond_eq_ite, decide_eq_true_eq]
  split_ifs <;> rfl

theorem bmTU_fst (NT r1 k0 j t X i : ℕ) : Nat.blt i t = (bmTU NT r1 k0 j t X i).1 := by
  unfold bmTU
  simp only [pblt]
  split_ifs with h <;> simp [h]

def xsM2 (k0 j q : ℕ) : ℕ := cond (Nat.blt q (Nat.sub j 2)) (Nat.add (Nat.sub k0 j) q) (Nat.sub k0 1)

theorem xsM2_eq (k0 j q : ℕ) : xsM2 k0 j q = xsM k0 j q := by
  unfold xsM2 xsM
  simp only [pblt, psub, padd, Bool.cond_eq_ite, decide_eq_true_eq]

def bmUU2 (NT r1 k0 j t Y : ℕ) (i : ℕ) : ℕ :=
  cond (Nat.beq i 0) Y
    (cond (Nat.ble i t) (Nat.add (Nat.sub (Nat.sub NT r1) t) (ilIdx2 t (Nat.sub i 1)))
      (xsM2 k0 j (ilIdx2 (Nat.sub j 1) (Nat.sub (Nat.sub j 2) (Nat.sub (Nat.sub i 1) t)))))

theorem bmUU2_eq (NT r1 k0 j t Y i : ℕ) : bmUU2 NT r1 k0 j t Y i = (bmUU NT r1 k0 j t Y i).2 := by
  unfold bmUU2 bmUU
  simp only [pbeq, pble, psub, padd, ilIdx2_eq, xsM2_eq, Bool.cond_eq_ite, decide_eq_true_eq]
  split_ifs <;> rfl

def isTUU (t i : ℕ) : Bool := and (not (Nat.beq i 0)) (Nat.ble i t)

theorem bmUU_fst (NT r1 k0 j t Y i : ℕ) : isTUU t i = (bmUU NT r1 k0 j t Y i).1 := by
  unfold isTUU bmUU
  simp only [pbeq, pble]
  split_ifs <;> simp_all

/-! ## Model values -/

def hE2 (et eu : ℕ) (isT : Bool) (a : ℕ) : ℕ := cond isT (tg et a) (tg eu a)

def lam2 (NE NEV NT D1 pen tE ev tt eu et : ℕ) (isT : ℕ → Bool) (idx : ℕ → ℕ) (d : ℕ) : ℕ :=
  cond (Nat.blt d tE)
    (Nat.sub (Nat.sub (Nat.sub NE D1) (hE2 et eu (isT d) (idx d)))
      (hE2 et eu (isT (Nat.succ d)) (idx (Nat.succ d))))
    (cond (and (not (isT d)) (not (isT (Nat.succ d))))
      (Nat.add (Nat.sub (Nat.sub (Nat.sub NEV D1) (tg ev (idx d))) (tg ev (idx (Nat.succ d))))
        (Nat.sub (Nat.sub (Nat.sub NT pen) (tg tt (idx d))) (tg tt (idx (Nat.succ d))))) 0)

def tabsOf (ev tt eu nu et : ℕ) : Tabs := ⟨tget ev, tget tt, tget eu, tget nu, tget et⟩

theorem lam2_eq (n D1 pen tE ev tt eu nu et : ℕ) (isT : ℕ → Bool) (idx : ℕ → ℕ)
    (bm : ℕ → Bool × ℕ) (hT : ∀ i, isT i = (bm i).1) (hI : ∀ i, idx i = (bm i).2) (d : ℕ) :
    lam2 (n / 2 - n / 6) (n / 2) ((n + 3) / 6) D1 pen tE ev tt eu et isT idx d =
      modelF n (tabsOf ev tt eu nu et) D1 pen tE bm d := by
  unfold lam2 modelF hE2 hEof tabsOf
  simp only [hT, hI, Nat.succ_eq_add_one, tg_eq, pblt, psub, padd, Bool.cond_eq_ite,
    decide_eq_true_eq]
  cases (bm d).1 <;> cases (bm (d + 1)).1 <;> simp

/-! ## Fused histogram and goodness test -/

def loopH (lam : ℕ → ℕ) (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => loopH lam b m k (Nat.add acc (Nat.pow b (cond (Nat.ble (lam k) m) (lam k) m)))

theorem loopH_eq (lam : ℕ → ℕ) (b m : ℕ) : ∀ k acc,
    loopH lam b m k acc = acc + hsum0 b m ((List.range k).map lam) := by
  intro k
  induction k with
  | zero => intro acc; simp [loopH, hsum0]
  | succ k ih =>
    intro acc
    rw [loopH, ih, List.range_succ, List.map_append]
    unfold hsum0
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    have : cond (Nat.ble (lam k) m) (lam k) m = min (lam k) m := by
      simp only [pble, Bool.cond_eq_ite, decide_eq_true_eq]
      split_ifs with h <;> omega
    rw [this]
    show acc + b ^ min (lam k) m + _ = _
    omega

def goV2 (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, k, acc, H =>
    and (Nat.ble (Nat.add acc (Nat.mod H b)) k)
      (goV2 b f (Nat.succ k) (Nat.add acc (Nat.mod H b)) (Nat.div H b))

theorem goV2_eq (b : ℕ) : ∀ f k acc H, goV2 b f k acc H = goV b f k acc H := by
  intro f
  induction f with
  | zero => intro k acc H; rfl
  | succ f ih =>
    intro k acc H
    rw [goV2, goV, ih]
    rfl

/-! ## The leaf -/

def leaf2 (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) : Bool :=
  let NT := (n + 3) / 6
  let k0 := D0 + r0 + 1
  let D1' := min D1 (N - 1 - r0)
  let r1' := min r1 NT
  let t := m + 1 - j
  if sh = 0 then
    decide (1 ≤ j ∧ j ≤ m ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 1 + r1' + tget tt (k0 - 1) ≤ NT) &&
      goV2 (m + 1) m 0 0 (loopH (lam2 (n / 2 - n / 6) (n / 2) NT D1' (r1' + t) t ev tt eu et
        (fun i => Nat.blt i t) (bmTU2 NT r1' k0 j t (NT - 1 - r1' - tg tt (k0 - 1)))) (m + 1) m m 0)
  else
    decide (2 ≤ j ∧ j ≤ m + 1 ∧ j ≤ k0 ∧ t + r1' ≤ NT ∧ 2 + tget nu (k0 - 1) ≤ k0) &&
      goV2 (m + 1) m 0 0 (loopH (lam2 (n / 2 - n / 6) (n / 2) NT D1' (r1' + t) (uuE t) ev tt eu et
        (isTUU t) (bmUU2 NT r1' k0 j t (k0 - 2 - tg nu (k0 - 1)))) (m + 1) m m 0)

theorem leaf2_eq (n N ev tt eu nu et m D0 D1 r0 r1 sh j : ℕ) :
    leaf2 n N ev tt eu nu et m D0 D1 r0 r1 sh j =
      leafOK n N (tabsOf ev tt eu nu et) m D0 D1 r0 r1 sh j := by
  unfold leaf2 leafOK goodB3
  simp only [goV2_eq, loopH_eq, Nat.zero_add, tg_eq]
  split_ifs with hsh
  · congr 3
    congr 1
    funext d
    exact lam2_eq n _ _ _ ev tt eu nu et _ _ _ (bmTU_fst _ _ _ _ _ _) (bmTU2_eq _ _ _ _ _ _) d
  · congr 3
    congr 1
    funext d
    exact lam2_eq n _ _ _ ev tt eu nu et _ _ _ (bmUU_fst _ _ _ _ _ _) (bmUU2_eq _ _ _ _ _ _) d

/-! ## Trees -/

def chkT2 (n N ev tt eu nu et : ℕ) (m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, D0, D1, r0, r1, c :: rest =>
    if c = 0 then (if N < D0 + r0 + 1 ∨ (n + 3) / 6 < r0 then some rest else none)
    else if c = 1 then
      match rest with
      | sh :: j :: rest' =>
        if leaf2 n N ev tt eu nu et m D0 D1 r0 r1 sh j then some rest' else none
      | _ => none
    else if c = 2 then
      match rest with
      | mid :: rest' =>
        match chkT2 n N ev tt eu nu et m fuel D0 mid r0 r1 rest' with
        | some rest'' => chkT2 n N ev tt eu nu et m fuel (mid + 1) D1 r0 r1 rest''
        | none => none
      | _ => none
    else if c = 3 then
      match rest with
      | mid :: rest' =>
        match chkT2 n N ev tt eu nu et m fuel D0 D1 r0 mid rest' with
        | some rest'' => chkT2 n N ev tt eu nu et m fuel D0 D1 (mid + 1) r1 rest''
        | none => none
      | _ => none
    else none

theorem chkT2_eq (n N ev tt eu nu et m : ℕ) : ∀ fuel D0 D1 r0 r1 l,
    chkT2 n N ev tt eu nu et m fuel D0 D1 r0 r1 l =
      chkT n N (tabsOf ev tt eu nu et) m fuel D0 D1 r0 r1 l := by
  intro fuel
  induction fuel with
  | zero => intro D0 D1 r0 r1 l; rfl
  | succ fuel ih =>
    intro D0 D1 r0 r1 l
    cases l with
    | nil => rfl
    | cons c rest =>
      simp only [chkT2, chkT]
      split_ifs <;> rcases rest with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [leaf2_eq, ih]
      all_goals (split <;> simp_all)

def chkM2 (n : ℕ) (C : Cert) (m : ℕ) : Bool :=
  (chkT2 n C.uL.length C.ev C.tt C.eu C.nu C.et m ((C.trees.getD (m - 1) []).length + 1) 0
    C.uL.length 0 ((n + 3) / 6) (C.trees.getD (m - 1) [])).isSome

theorem chkM2_eq (n : ℕ) (C : Cert) (m : ℕ) : chkM2 n C m = chkM n C m := by
  unfold chkM2 chkM
  rw [chkT2_eq]
  rfl

theorem chkM_of_chkM2 {n : ℕ} {C : Cert} {m : ℕ} (h : chkM2 n C m = true) : chkM n C m = true := by
  rw [← chkM2_eq]; exact h

end Cn
end Erdos883

/-! ## Tables: counting along arithmetic progressions with `Nat.gcd` -/

namespace Erdos883
namespace Cn

def cntAP (x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | c + 1, y, k, acc => cntAP x c (Nat.add y k) k (cond (Nat.beq (Nat.gcd x y) 1) acc (Nat.succ acc))

theorem cntAP_eq (x : ℕ) : ∀ c y k acc, cntAP x c y k acc = acc + cntNC (List.range' y c k) x := by
  intro c
  induction c with
  | zero => intro y k acc; simp [cntAP, cntNC]
  | succ c ih =>
    intro y k acc
    rw [cntAP, ih, List.range'_succ]
    unfold cntNC
    simp only [padd, pbeq, Bool.cond_eq_ite, decide_eq_true_eq, List.filter_cons]
    by_cases h : Nat.gcd x y = 1
    · simp [h]
    · simp [h]; omega

def cEv (n x : ℕ) : ℕ := cntAP x (n / 2) 2 2 0
def cT (n x : ℕ) : ℕ := cntAP x ((n + 3) / 6) 3 6 0
def cE (n x : ℕ) : ℕ := cntAP x ((n + 2) / 6) 4 6 (cntAP x ((n + 4) / 6) 2 6 0)
def cU (n x : ℕ) : ℕ := cntAP x ((n + 1) / 6) 5 6 (cntAP x ((n + 5) / 6) 1 6 0) - 1

theorem cEv_eq (n x : ℕ) : cEv n x = cntNC (lEv n) x := by
  unfold cEv lEv; rw [cntAP_eq]; simp
theorem cT_eq (n x : ℕ) : cT n x = cntNC (lT n) x := by
  unfold cT lT; rw [cntAP_eq]; simp
theorem cntNC_append (L L' : List ℕ) (x : ℕ) : cntNC (L ++ L') x = cntNC L x + cntNC L' x := by
  unfold cntNC; simp
theorem cE_eq (n x : ℕ) : cE n x = cntNC (lE n) x := by
  unfold cE lE; rw [cntAP_eq, cntAP_eq, cntNC_append]; simp

theorem ncL_le_cU {n x : ℕ} (hx : x ∈ lU n) : ncL n x ≤ cU n x := by
  unfold cU ncL
  rw [cntAP_eq, cntAP_eq, Nat.zero_add]
  have e : cntNC (List.range' 1 ((n + 5) / 6) 6) x + cntNC (List.range' 5 ((n + 1) / 6) 6) x =
      cntNC (lU n) x := by rw [lU, cntNC_append]
  rw [e]
  unfold cntNC
  rw [List.filter_filter]
  by_cases h1 : x = 1
  · subst h1
    have : ∀ L : List ℕ, (L.filter fun y => !(Nat.gcd 1 y == 1) && !(y == 1)) = [] := by
      intro L; rw [List.filter_eq_nil_iff]; intro y _; simp
    rw [this]; simp
  · have hlt : ((lU n).filter fun y => !(Nat.gcd x y == 1) && !(y == x)).length <
        ((lU n).filter fun y => !(Nat.gcd x y == 1)).length := by
      have hsub : ((lU n).filter fun y => !(Nat.gcd x y == 1) && !(y == x)) =
          ((lU n).filter fun y => !(Nat.gcd x y == 1)).filter fun y => !(y == x) := by
        rw [List.filter_filter]
        congr 1
        funext y
        rw [Bool.and_comm]
      rw [hsub]
      apply List.length_filter_lt_length_iff_exists.2
      refine ⟨x, ?_, by simp⟩
      rw [List.mem_filter]
      refine ⟨hx, ?_⟩
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, lU, List.mem_append, mem_range'_iff (by norm_num), mem_range'_iff (by norm_num)] at hx
        omega
      simp [Nat.gcd_self, h1]
    omega

def chkSuf2 (h : ℕ → ℕ) (T : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: l, i => and (and (Nat.ble (h x) (tg T i)) (Nat.ble (tg T (Nat.succ i)) (tg T i)))
      (chkSuf2 h T l (Nat.succ i))

theorem chkSuf2_imp (h h' : ℕ → ℕ) (T : ℕ) : ∀ (l : List ℕ) (i : ℕ), (∀ x ∈ l, h x ≤ h' x) →
    chkSuf2 h' T l i = true → checkSufB h (tget T) l i = true := by
  intro l
  induction l with
  | nil => intro i _ _; rfl
  | cons x l ih =>
    intro i hle hc
    simp only [chkSuf2, checkSufB, Bool.and_eq_true, pble, decide_eq_true_eq, tg_eq,
      Nat.succ_eq_add_one] at hc ⊢
    refine ⟨⟨le_trans (hle x (by simp)) hc.1.1, hc.1.2⟩, ih _ (fun y hy => hle y (by simp [hy])) hc.2⟩

theorem h1_of {n : ℕ} {C : Cert} (h : chkSuf2 (cEv n) C.ev C.uL 0 = true) :
    checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true :=
  chkSuf2_imp _ _ _ _ _ (fun x _ => (cEv_eq n x).ge) h
theorem h2_of {n : ℕ} {C : Cert} (h : chkSuf2 (cT n) C.tt C.uL 0 = true) :
    checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true :=
  chkSuf2_imp _ _ _ _ _ (fun x _ => (cT_eq n x).ge) h
theorem h3_of {n : ℕ} {C : Cert} (h : chkSuf2 (cE n) C.eu C.uL 0 = true) :
    checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true :=
  chkSuf2_imp _ _ _ _ _ (fun x _ => (cE_eq n x).ge) h
theorem h5_of {n : ℕ} {C : Cert} (h : chkSuf2 (cE n) C.et C.tL 0 = true) :
    checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true :=
  chkSuf2_imp _ _ _ _ _ (fun x _ => (cE_eq n x).ge) h
theorem h4_of {n : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h : chkSuf2 (cU n) C.nu C.uL 0 = true) :
    checkSufB (ncL n) (tget C.nu) C.uL 0 = true := by
  have hv' := valid_of_validB hv
  refine chkSuf2_imp _ _ _ _ _ (fun x hx => ncL_le_cU ?_) h
  rw [← mem_lU]; exact (hv'.2.2.1 x).1 hx

end Cn
end Erdos883

/-! ## Rank lists: a cheaper duplicate test -/

namespace Erdos883
namespace Cn

def memB (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => or (Nat.beq x y) (memB x l)

theorem memB_sound (x : ℕ) : ∀ l : List ℕ, x ∈ l → memB x l = true := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons y l ih =>
    intro h
    simp only [memB, pbeq, Bool.or_eq_true, decide_eq_true_eq]
    rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)

def nodupB : List ℕ → Bool
  | [] => true
  | x :: l => and (not (memB x l)) (nodupB l)

theorem nodupB_sound : ∀ l : List ℕ, nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x l ih =>
    intro h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, ih h.2⟩
    have := memB_sound x l hx
    rw [h.1] at this
    exact Bool.false_ne_true this

def validB2 (n : ℕ) (uL tL : List ℕ) : Bool :=
  nodupB uL && nodupB tL &&
    uL.all (fun x => decide (1 ≤ x ∧ x ≤ n) && pU x) &&
    tL.all (fun x => decide (1 ≤ x ∧ x ≤ n) && pT x) &&
    decide (((List.range' 1 n).filter pU).length ≤ uL.length) &&
    decide (((List.range' 1 n).filter pT).length ≤ tL.length)

theorem validB_of_validB2 {n : ℕ} {uL tL : List ℕ} (h : validB2 n uL tL = true) :
    validB n uL tL = true := by
  unfold validB2 at h
  unfold validB
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact decide_eq_true (nodupB_sound _ h1)
  · exact decide_eq_true (nodupB_sound _ h2)

end Cn
end Erdos883
