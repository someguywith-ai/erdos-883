import Erdos883.TreeCert4b

/-!
# Bitmask version of the graph-domination checker (agent L7)

Same search-tree semantics as `goT4`/`goT5`, but the predecessor sets are stored as bitmasks:
slot `x` of the big number `PM` (`smask PM x`, 128 bits) is the mask of `{x} ∪ pred x`.
At a branch on `x`: `New = S \ D` is computed as `S ^^^ (S &&& D)`, the test "`New` meets `K`"
is one `&&&`, the child deleted set is `D ||| S`, and `|New|` is the length of `bitsL 128 New`,
which peels off the highest set bit with `Nat.log2` (all kernel-accelerated operations).
This avoids filtering a predecessor list at every branch.

Down-closure is now with respect to the masks (`DCm`), and the WLOG `exists_cycle_of_dc6` needs
every set bit `y ≠ x` of `smask PM x` (`x ≤ n`) to be a verified domination (`predOk6B`).
-/

namespace Erdos883

open Finset

/-! ### Set bits of a number -/

/-- The set bits of `v`, highest first (fuel `f`; correct when `v < 2^f`). -/
def bitsL : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, v => if Nat.beq v 0 then [] else
      Nat.log2 v :: bitsL f (Nat.sub v (Nat.shiftLeft 1 (Nat.log2 v)))

theorem bitsL_spec : ∀ (f v : ℕ), v < 2 ^ f →
    (bitsL f v).Nodup ∧ ∀ y, y ∈ bitsL f v ↔ v.testBit y = true
  | 0, v, hv => by
    have : v = 0 := by simpa using hv
    subst this; simp [bitsL]
  | f + 1, v, hv => by
    by_cases h0 : v = 0
    · subst h0; simp [bitsL]
    · have hb : Nat.beq v 0 = false := by simpa [beq_eq'] using h0
      simp only [bitsL, hb, Bool.false_eq_true, ite_false]
      rw [sl_eq]
      set i := Nat.log2 v with hi
      have h1 : 2 ^ i ≤ v := Nat.log2_self_le h0
      have h2 : v < 2 ^ (i + 1) := Nat.lt_log2_self
      set w := Nat.sub v (2 ^ i) with hw
      have hw' : w = v - 2 ^ i := rfl
      have hwlt : w < 2 ^ i := by rw [hw', pow_succ] at *; omega
      have hvw : v = 2 ^ i + w := by omega
      have hif : i ≤ f := by
        by_contra hc
        have : 2 ^ (f + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hwf : w < 2 ^ f := lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by norm_num) hif)
      obtain ⟨ih1, ih2⟩ := bitsL_spec f w hwf
      have hwi : w.testBit i = false := Nat.testBit_lt_two_pow hwlt
      refine ⟨List.nodup_cons.2 ⟨fun h => by rw [(ih2 i).1 h] at hwi; exact absurd hwi (by decide), ih1⟩,
        fun y => ?_⟩
      rw [List.mem_cons, ih2 y, hvw]
      rcases lt_trichotomy y i with hy | rfl | hy
      · rw [Nat.testBit_two_pow_add_gt hy]; constructor
        · rintro (h | h); · omega
          · exact h
        · exact Or.inr
      · rw [Nat.testBit_two_pow_add_eq, hwi]; simp
      · have h3 : 2 ^ i + w < 2 ^ y :=
          lt_of_lt_of_le (by rw [← hvw]; exact h2) (Nat.pow_le_pow_right (by norm_num) hy)
        have h4 : w < 2 ^ y := lt_of_le_of_lt (by omega) h3
        rw [Nat.testBit_lt_two_pow h3, Nat.testBit_lt_two_pow h4]
        simp only [Bool.false_eq_true, or_false, iff_false]; omega

/-- Slot `x` (128 bits) of `PM`: the mask of `{x} ∪ pred x`. -/
def smask (PM x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight PM (Nat.mul 128 x)) (Nat.sub (Nat.shiftLeft 1 128) 1)

theorem smask_testBit_ge {PM x i : ℕ} (hi : 128 ≤ i) : (smask PM x).testBit i = false := by
  unfold smask
  change ((PM >>> (128 * x)) &&& (Nat.shiftLeft 1 128 - 1)).testBit i = false
  rw [sl_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  simp; omega

/-- Down-closure with respect to the masks. -/
def DCm (PM : ℕ) (S : ℕ → Prop) : Prop := ∀ x, S x → ∀ y, (smask PM x).testBit y = true → S y

def Good6 (n k PM b D K : ℕ) : Prop :=
  ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ E, D.testBit x = false) → (∀ x ∈ E, K.testBit x = false) →
    DCm PM (fun z => D.testBit z = true ∨ z ∈ E) →
    ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E

/-- `New = S \ D` as a mask. -/
def nwM (PM D x : ℕ) : ℕ := Nat.xor (smask PM x) (Nat.land (smask PM x) D)

theorem nwM_testBit (PM D x y : ℕ) :
    (nwM PM D x).testBit y = ((smask PM x).testBit y && !D.testBit y) := by
  unfold nwM
  change ((smask PM x) ^^^ ((smask PM x) &&& D)).testBit y = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases (smask PM x).testBit y <;> cases D.testBit y <;> rfl

theorem nwM_lt (PM D x : ℕ) : nwM PM D x < 2 ^ 128 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [nwM_testBit, smask_testBit_ge hi, Bool.false_and]

theorem nwL_spec (PM D x : ℕ) : (bitsL 128 (nwM PM D x)).Nodup ∧
    ∀ y, y ∈ bitsL 128 (nwM PM D x) ↔ ((smask PM x).testBit y = true ∧ D.testBit y = false) := by
  obtain ⟨h1, h2⟩ := bitsL_spec 128 _ (nwM_lt PM D x)
  refine ⟨h1, fun y => ?_⟩
  rw [h2, nwM_testBit]
  cases (smask PM x).testBit y <;> cases D.testBit y <;> simp

def blocked6 (b K nw : ℕ) : Bool := !Nat.beq (Nat.land nw K) 0 || Nat.blt b (bitsL 128 nw).length

def branch6 (PM : ℕ) (g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)) (b D : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List ℕ)
  | [], _, s => some s
  | x :: xs, K, s =>
    if tbF K x then branch6 PM g b D xs K s
    else if blocked6 b K (nwM PM D x) then branch6 PM g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s
    else match g (b - (bitsL 128 (nwM PM D x)).length) (Nat.lor D (smask PM x)) K s with
      | none => none
      | some s' => branch6 PM g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s'

theorem branch6_sound {n k b D PM : ℕ}
    {g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)}
    (hg : ∀ b D K s r, g b D K s = some r → Good6 n k PM b D K) :
    ∀ (xs : List ℕ) (K : ℕ) (s r : List ℕ), branch6 PM g b D xs K s = some r →
      ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ E, D.testBit x = false) →
        (∀ x ∈ E, K.testBit x = false) → DCm PM (fun z => D.testBit z = true ∨ z ∈ E) →
        (∃ x ∈ xs, x ∈ E) → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E
  | [], _, _, _, _, _, _, _, _, _, hx => by simp at hx
  | x :: xs, K, s, r, h, E, hE, hD, hK, hdc, hx => by
    have tail : ∀ K' s', branch6 PM g b D xs K' s' = some r → (∀ z ∈ E, K'.testBit z = false) →
        x ∉ E → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E := by
      intro K' s' h' hK' hxE
      refine branch6_sound hg xs K' s' r h' E hE hD hK' hdc ?_
      obtain ⟨y, hy, hyE⟩ := hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hyE hxE
      · exact ⟨y, hy, hyE⟩
    have hK2 : x ∉ E → ∀ z ∈ E, (Nat.lor K (Nat.shiftLeft 1 x)).testBit z = false := by
      intro hxE z hz
      change (K ||| Nat.shiftLeft 1 x).testBit z = false
      rw [sl_eq, Nat.testBit_or, Nat.testBit_two_pow, hK z hz]
      simp only [Bool.false_or, decide_eq_false_iff_not]
      rintro rfl; exact hxE hz
    obtain ⟨hnd, hmem⟩ := nwL_spec PM D x
    set nw := bitsL 128 (nwM PM D x) with hnw
    have hsub : x ∈ E → ∀ y ∈ nw, y ∈ E := fun hxE y hy => by
      obtain ⟨h1, h2⟩ := (hmem y).1 hy
      rcases hdc x (Or.inr hxE) y h1 with h | h
      · rw [h2] at h; exact absurd h (by decide)
      · exact h
    have hlen : x ∈ E → nw.length ≤ E.card := fun hxE => by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card (fun y hy => hsub hxE y (List.mem_toFinset.1 hy))
    simp only [branch6, tbF_eq] at h
    try simp only [← hnw] at h
    split_ifs at h with h1 h2
    · exact tail K s h hK (fun hxE => by simp [hK x hxE] at h1)
    · have hxE : x ∉ E := by
        intro hxE
        simp only [blocked6, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, beq_eq',
          beq_eq_false_iff_ne] at h2
        rcases h2 with h2 | h2
        · apply h2
          apply Nat.eq_of_testBit_eq
          intro y
          change ((nwM PM D x) &&& K).testBit y = Nat.testBit 0 y
          rw [Nat.testBit_and, Nat.zero_testBit]
          cases hy : (nwM PM D x).testBit y
          · rfl
          · have hy' : y ∈ nw := by
              rw [nwM_testBit, Bool.and_eq_true, Bool.not_eq_true'] at hy
              exact (hmem y).2 hy
            simp [hK y (hsub hxE y hy')]
        · have := hlen hxE; rw [← hnw] at h2; omega
      exact tail _ s h (hK2 hxE) hxE
    · split at h
      · simp at h
      · rename_i s' hs'
        by_cases hxE : x ∈ E
        · have hsub' := hsub hxE
          have hl := hlen hxE
          have key : ∀ z, ((Nat.lor D (smask PM x)).testBit z = true ∨ z ∈ E \ nw.toFinset) ↔
              (D.testBit z = true ∨ z ∈ E) := by
            intro z
            change (D ||| smask PM x).testBit z = true ∨ _ ↔ _
            rw [Nat.testBit_or, Bool.or_eq_true, Finset.mem_sdiff, List.mem_toFinset]
            constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · by_cases hz : D.testBit z = true
                · exact Or.inl hz
                · exact Or.inr (hsub' z ((hmem z).2 ⟨h, by simpa using hz⟩))
              · exact Or.inr h.1
            · rintro (h | h)
              · exact Or.inl (Or.inl h)
              · by_cases hz : z ∈ nw
                · exact Or.inl (Or.inr ((hmem z).1 hz).1)
                · exact Or.inr ⟨h, hz⟩
          obtain ⟨c, hc, hcv⟩ := hg _ _ _ _ _ hs' (E \ nw.toFinset)
            (by
              rw [Finset.card_sdiff_of_subset (fun y hy => hsub' y (List.mem_toFinset.1 hy)),
                List.toFinset_card_of_nodup hnd]
              omega)
            (by
              intro z hz
              rw [Finset.mem_sdiff, List.mem_toFinset] at hz
              change (D ||| smask PM x).testBit z = false
              rw [Nat.testBit_or, hD z hz.1, Bool.false_or]
              by_contra hc
              exact hz.2 ((hmem z).2 ⟨by simpa using hc, hD z hz.1⟩))
            (fun z hz => hK z (Finset.mem_sdiff.1 hz).1)
            (fun a ha y hp => (key y).2 (hdc a ((key a).1 ha) y hp))
          refine ⟨c, hc, fun z hz => ?_⟩
          obtain ⟨h1, h2⟩ := hcv z hz
          change (D ||| smask PM x).testBit z = false at h1
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at h1
          refine ⟨h1.1, fun hzE => h2 (Finset.mem_sdiff.2 ⟨hzE, fun hzn => ?_⟩)⟩
          have := ((hmem z).1 (List.mem_toFinset.1 hzn)).1
          rw [h1.2] at this; exact absurd this (by decide)
        · exact tail _ s' h (hK2 hxE) hxE

def goT6 (n k PM : ℕ) (A : List St) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, b, D, K, e :: s =>
    if Nat.beq e 0 then (if memSt b D K A then some s else none)
    else if nodeOk5 n k D e then
      branch6 PM (goT6 n k PM A f) b D (decodeCyc7 k e) K s
    else none

def AllGood6 (n k PM : ℕ) : List St → Prop
  | [] => True
  | a :: as => Good6 n k PM a.1 a.2.1 a.2.2 ∧ AllGood6 n k PM as

theorem allGood6_mem {n k PM : ℕ} : ∀ {A : List St}, AllGood6 n k PM A →
    ∀ a ∈ A, Good6 n k PM a.1 a.2.1 a.2.2
  | [], _, _, h => by simp at h
  | a :: as, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact allGood6_mem h.2 b hb

theorem goT6_sound {n k PM : ℕ} {A : List St} (hA : AllGood6 n k PM A) :
    ∀ (f b D K : ℕ) (s r : List ℕ), goT6 n k PM A f b D K s = some r → Good6 n k PM b D K
  | 0, _, _, _, _, _, h => by simp [goT6] at h
  | _ + 1, _, _, _, [], _, h => by simp [goT6] at h
  | f + 1, b, D, K, e :: s, r, h => by
    simp only [goT6] at h
    split_ifs at h with h0 h1 h2
    · exact allGood6_mem hA (b, D, K) (memSt_spec h1)
    · obtain ⟨hc, hcD⟩ := nodeOk5_spec h2
      intro E hE hD hK hdc
      by_cases hcE : ∀ x ∈ decodeCyc7 k e, x ∉ E
      · exact ⟨_, hc, fun x hx => ⟨hcD x hx, hcE x hx⟩⟩
      · push Not at hcE
        exact branch6_sound (goT6_sound hA f) _ K s r h E hE hD hK hdc hcE

theorem good6_of_goT {n k f b D K PM : ℕ} {s : List ℕ} {A : List St}
    (hA : AllGood6 n k PM A) (h : (goT6 n k PM A f b D K s).isSome = true) : Good6 n k PM b D K := by
  cases hs : goT6 n k PM A f b D K s with
  | none => simp [hs] at h
  | some r => exact goT6_sound hA f b D K s r hs

/-! ### The mask table and the WLOG -/

def predOk6B (n PM : ℕ) : Bool :=
  (List.range (n + 1)).all (fun x => (bitsL 128 (smask PM x)).all (fun y => Nat.beq y x ||
    (Nat.ble 2 x && Nat.ble 1 y && Nat.ble y n && domB n y x && Nat.blt (psi n y) (psi n x))))

theorem smask_lt (PM x : ℕ) : smask PM x < 2 ^ 128 :=
  Nat.lt_pow_two_of_testBit _ (fun _ hi => smask_testBit_ge hi)

theorem pairOk_of6 {n PM : ℕ} (h : predOk6B n PM = true) {x y : ℕ} (hx : x ≤ n)
    (hy : (smask PM x).testBit y = true) (hyx : y ≠ x) : PairOk n y x := by
  simp only [predOk6B, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    Nat.ble_eq, Nat.blt_eq, beq_eq', beq_iff_eq] at h
  rcases h x (by omega) y ((bitsL_spec 128 _ (smask_lt PM x)).2 y |>.2 hy) with h | h
  · exact absurd h hyx
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, h2, h3, hyx, domB_spec h4, h5⟩

theorem exists_cycle_of_dc6 {n k PM : ℕ} (hPM : predOk6B n PM = true)
    (h : Good6 n k PM (n - (f n + 1)) 0 0) :
    ∀ (s : ℕ) (E : Finset ℕ), E ⊆ Icc 1 n → E.card ≤ n - (f n + 1) → ∑ z ∈ E, psi n z = s →
      ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ E := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro E hE hcard hs
  by_cases hdc : DCm PM (fun z => (0 : ℕ).testBit z = true ∨ z ∈ E)
  · obtain ⟨c, hc, hcv⟩ := h E hcard (by simp) (by simp) hdc
    exact ⟨c, hc, fun x hx => (hcv x hx).2⟩
  · simp only [DCm, Nat.zero_testBit, Bool.false_eq_true, false_or, not_forall] at hdc
    obtain ⟨x, hxE, y, hyp, hyE⟩ := hdc
    have hxn : x ≤ n := (Finset.mem_Icc.1 (hE hxE)).2
    have hp := pairOk_of6 hPM hxn hyp (fun h => hyE (h ▸ hxE))
    have hyE' : y ∉ E.erase x := fun h => hyE (Finset.mem_of_mem_erase h)
    set E' := insert y (E.erase x) with hE'
    have hlt := hp.lt
    have hsum : ∑ z ∈ E', psi n z < s := by
      rw [hE', Finset.sum_insert hyE', ← hs, ← Finset.sum_erase_add E (psi n) hxE]
      omega
    obtain ⟨c, hc, hcv⟩ := ih _ hsum E'
      (by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_Icc.2 ⟨hp.one_le, hp.le_n⟩
        · exact hE (Finset.mem_of_mem_erase hz))
      (by rw [Finset.card_insert_of_notMem hyE', Finset.card_erase_of_mem hxE]
          have : 0 < E.card := Finset.card_pos.2 ⟨x, hxE⟩
          omega)
      rfl
    have hyc : y ∉ c := fun h => hcv y h (Finset.mem_insert_self _ _)
    by_cases hxc : x ∈ c
    · refine ⟨_, cyc_swap4 hc hxc hyc hp, fun z hz hzE => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      by_cases hwx : w = x
      · simp only [hwx, ite_true] at hzE; exact hyE hzE
      · simp only [hwx, ite_false] at hzE
        exact hcv w hw (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hwx, hzE⟩))
    · refine ⟨c, hc, fun z hz hzE => ?_⟩
      have hzx : z ≠ x := fun h => hxc (h ▸ hz)
      exact hcv z hz (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzx, hzE⟩))

theorem cycle_of_good6 {n k PM : ℕ} (hk : 0 < k) (hPM : predOk6B n PM = true)
    (h : Good6 n k PM (n - (f n + 1)) 0 0)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : (Icc 1 n \ B).card ≤ n - (f n + 1) := by
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hok, hv⟩ := exists_cycle_of_dc6 hPM h _ _ Finset.sdiff_subset hD rfl
  refine hasCycle_of_list hk hok (fun x hx => ?_)
  have hxI := hok.2.2.1 x hx
  have hxD := hv x hx
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)

end Erdos883
