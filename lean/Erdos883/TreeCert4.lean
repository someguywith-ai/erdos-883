import Erdos883.TreeCert3

/-!
# Search-tree certificates with graph-domination pruning (agent L7)

**WLOG (graph domination).** In `G([1,n])`, say `y` *dominates* `x` when every `a ∈ [1,n]`,
`a ≠ y`, coprime to `x` is coprime to `y` (`N(x) \ {y} ⊆ N(y)`). If a cycle avoids `E - x + y`
and passes through `x`, replacing `x` by `y` gives a cycle avoiding `E` (`cyc_swap4`). This
generalizes L2's `precB` (`y ∣ x^6`): e.g. `1` and every prime `p > n/2` dominate every vertex.

A predecessor table `pf` (one big number `PB`, decoded by `predOf4`) is accepted by `predOk4B`
when every listed pair `y ∈ pf x` is a domination with `psi n y < psi n x`, where
`psi n z = 64 · #{a ∈ [1,n] : gcd a z ≠ 1} + z`. Each swap strictly lowers `∑_{z∈E} psi n z`,
so only deletion sets `E` down-closed for `pf` need to be checked (`exists_cycle_of_dc4`).

**Checker.** `goT4` is L2's `goT3` with the predecessor function `pf` as a parameter and
`Good4` (down-closure with respect to `pf`) in place of `Good2`. Soundness: `good4_of_goT`.
-/

namespace Erdos883

open Finset

/-- Down-closure of a set with respect to a predecessor function. -/
def DCf (pf : ℕ → List ℕ) (S : ℕ → Prop) : Prop := ∀ x, S x → ∀ y ∈ pf x, S y

def Good4 (n k : ℕ) (pf : ℕ → List ℕ) (b D K : ℕ) : Prop :=
  ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ E, D.testBit x = false) → (∀ x ∈ E, K.testBit x = false) →
    DCf pf (fun z => D.testBit z = true ∨ z ∈ E) →
    ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E

/-- What the checker needs from `pf`: duplicate-free lists not containing `x`. -/
def PredOk4 (pf : ℕ → List ℕ) : Prop := ∀ x, (pf x).Nodup ∧ x ∉ pf x

def newL4 (pf : ℕ → List ℕ) (D x : ℕ) : List ℕ := (x :: pf x).filter (fun y => !tbF D y)

theorem newL4_nodup {pf : ℕ → List ℕ} (hPT : PredOk4 pf) (D x : ℕ) : (newL4 pf D x).Nodup :=
  List.Nodup.filter _ (List.nodup_cons.2 ⟨(hPT x).2, (hPT x).1⟩)

theorem newL4_sub {D x : ℕ} {pf : ℕ → List ℕ} {E : Finset ℕ}
    (hx : x ∈ E) (hdc : DCf pf (fun z => D.testBit z = true ∨ z ∈ E)) :
    ∀ y ∈ newL4 pf D x, y ∈ E := by
  intro y hy
  simp only [newL4, List.mem_filter, List.mem_cons, Bool.not_eq_true'] at hy
  obtain ⟨hy1 | hy1, hy2⟩ := hy
  · exact hy1 ▸ hx
  · rcases hdc x (Or.inr hx) y hy1 with h | h
    · simp [tbF_eq, h] at hy2
    · exact h

def branch4 (pf : ℕ → List ℕ) (g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)) (b D : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List ℕ)
  | [], _, s => some s
  | x :: xs, K, s =>
    if tbF K x then branch4 pf g b D xs K s
    else if blocked b K (newL4 pf D x) then branch4 pf g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s
    else match g (b - (newL4 pf D x).length) (D ||| maskOf (newL4 pf D x)) K s with
      | none => none
      | some s' => branch4 pf g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s'

theorem branch4_sound {n k b D : ℕ} {pf : ℕ → List ℕ} (hPT : PredOk4 pf)
    {g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)}
    (hg : ∀ b D K s r, g b D K s = some r → Good4 n k pf b D K) :
    ∀ (xs : List ℕ) (K : ℕ) (s r : List ℕ), branch4 pf g b D xs K s = some r →
      ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ E, D.testBit x = false) →
        (∀ x ∈ E, K.testBit x = false) → DCf pf (fun z => D.testBit z = true ∨ z ∈ E) →
        (∃ x ∈ xs, x ∈ E) → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E
  | [], _, _, _, _, _, _, _, _, _, hx => by simp at hx
  | x :: xs, K, s, r, h, E, hE, hD, hK, hdc, hx => by
    have tail : ∀ K' s', branch4 pf g b D xs K' s' = some r → (∀ z ∈ E, K'.testBit z = false) →
        x ∉ E → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E := by
      intro K' s' h' hK' hxE
      refine branch4_sound hPT hg xs K' s' r h' E hE hD hK' hdc ?_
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
    have hsub : x ∈ E → ∀ y ∈ newL4 pf D x, y ∈ E := fun hxE => newL4_sub hxE hdc
    have hlen : x ∈ E → (newL4 pf D x).length ≤ E.card := fun hxE => by
      rw [← List.toFinset_card_of_nodup (newL4_nodup hPT D x)]
      exact Finset.card_le_card (fun y hy => hsub hxE y (List.mem_toFinset.1 hy))
    simp only [branch4, tbF_eq] at h
    split_ifs at h with h1 h2
    · exact tail K s h hK (fun hxE => by simp [hK x hxE] at h1)
    · have hxE : x ∉ E := by
        intro hxE
        simp only [blocked, Bool.or_eq_true, List.any_eq_true, Nat.blt_eq, tbF_eq] at h2
        rcases h2 with ⟨y, hy, hyK⟩ | h2
        · simp [hK y (hsub hxE y hy)] at hyK
        · have := hlen hxE; omega
      exact tail _ s h (hK2 hxE) hxE
    · split at h
      · simp at h
      · rename_i s' hs'
        by_cases hxE : x ∈ E
        · set nw := newL4 pf D x with hnw
          have hnd : nw.Nodup := newL4_nodup hPT D x
          have hsub' := hsub hxE
          have hl := hlen hxE
          obtain ⟨c, hc, hcv⟩ := hg _ _ _ _ _ hs' (E \ nw.toFinset)
            (by
              rw [Finset.card_sdiff_of_subset (fun y hy => hsub' y (List.mem_toFinset.1 hy)),
                List.toFinset_card_of_nodup hnd]
              omega)
            (by
              intro z hz
              rw [Finset.mem_sdiff, List.mem_toFinset] at hz
              rw [Nat.testBit_or, hD z hz.1, Bool.false_or]
              by_contra hc
              exact hz.2 ((testBit_maskOf nw z).1 (by simpa using hc)))
            (fun z hz => hK z (Finset.mem_sdiff.1 hz).1)
            (by
              intro a ha y hp
              have key : ∀ z, ((D ||| maskOf nw).testBit z = true ∨ z ∈ E \ nw.toFinset) ↔
                  (D.testBit z = true ∨ z ∈ E) := by
                intro z
                rw [Nat.testBit_or, Bool.or_eq_true, testBit_maskOf, Finset.mem_sdiff,
                  List.mem_toFinset]
                constructor
                · rintro ((h | h) | h)
                  · exact Or.inl h
                  · exact Or.inr (hsub' z h)
                  · exact Or.inr h.1
                · rintro (h | h)
                  · exact Or.inl (Or.inl h)
                  · by_cases hz : z ∈ nw
                    · exact Or.inl (Or.inr hz)
                    · exact Or.inr ⟨h, hz⟩
              exact (key y).2 (hdc a ((key a).1 ha) y hp))
          refine ⟨c, hc, fun z hz => ?_⟩
          obtain ⟨h1, h2⟩ := hcv z hz
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at h1
          refine ⟨h1.1, fun hzE => h2 (Finset.mem_sdiff.2 ⟨hzE, fun hzn => ?_⟩)⟩
          have := (testBit_maskOf nw z).2 (List.mem_toFinset.1 hzn)
          rw [h1.2] at this; exact absurd this (by decide)
        · exact tail _ s' h (hK2 hxE) hxE

def goT4 (n k : ℕ) (pf : ℕ → List ℕ) (A : List St) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, b, D, K, e :: s =>
    if Nat.beq e 0 then (if memSt b D K A then some s else none)
    else if nodeOk3 n k D e then
      branch4 pf (goT4 n k pf A f) b D (decodeCyc k e) K s
    else none

/-- All assumed states are good. -/
def AllGood4 (n k : ℕ) (pf : ℕ → List ℕ) : List St → Prop
  | [] => True
  | a :: as => Good4 n k pf a.1 a.2.1 a.2.2 ∧ AllGood4 n k pf as

theorem allGood4_mem {n k : ℕ} {pf : ℕ → List ℕ} : ∀ {A : List St}, AllGood4 n k pf A →
    ∀ a ∈ A, Good4 n k pf a.1 a.2.1 a.2.2
  | [], _, _, h => by simp at h
  | a :: as, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact allGood4_mem h.2 b hb

theorem goT4_sound {n k : ℕ} {pf : ℕ → List ℕ} (hPT : PredOk4 pf) {A : List St}
    (hA : AllGood4 n k pf A) :
    ∀ (f b D K : ℕ) (s r : List ℕ), goT4 n k pf A f b D K s = some r → Good4 n k pf b D K
  | 0, _, _, _, _, _, h => by simp [goT4] at h
  | _ + 1, _, _, _, [], _, h => by simp [goT4] at h
  | f + 1, b, D, K, e :: s, r, h => by
    simp only [goT4] at h
    split_ifs at h with h0 h1 h2
    · exact allGood4_mem hA (b, D, K) (memSt_spec h1)
    · obtain ⟨hc, hcD⟩ := nodeOk3_spec h2
      intro E hE hD hK hdc
      by_cases hcE : ∀ x ∈ decodeCyc k e, x ∉ E
      · exact ⟨_, hc, fun x hx => ⟨hcD x hx, hcE x hx⟩⟩
      · push Not at hcE
        exact branch4_sound hPT (goT4_sound hPT hA f) _ K s r h E hE hD hK hdc hcE

/-! ### The predecessor table -/

/-- Predecessor list of `x` stored in the 512-bit slot `x` of `PB` (empty for `x > n`). -/
def predOf4 (n PB x : ℕ) : List ℕ :=
  if Nat.ble x n then decodeZ 80 (Nat.land (Nat.shiftRight PB (Nat.mul 512 x)) (Nat.sub (Nat.shiftLeft 1 512) 1))
  else []

/-- `y` dominates `x` in `G([1,n])`: every `a ∈ [1,n]`, `a ≠ y`, coprime to `x` is coprime to `y`. -/
def domB (n y x : ℕ) : Bool :=
  (List.range (n + 1)).all (fun a => Nat.beq a 0 || Nat.beq a y || !Nat.beq (Nat.gcd a x) 1 ||
    Nat.beq (Nat.gcd a y) 1)

theorem domB_spec {n y x : ℕ} (h : domB n y x = true) :
    ∀ a, 1 ≤ a → a ≤ n → a ≠ y → Nat.Coprime a x → Nat.Coprime a y := by
  intro a ha1 han hay hax
  simp only [domB, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_eq', beq_iff_eq,
    Bool.not_eq_true'] at h
  rcases h a (by omega) with ((h | h) | h) | h
  · omega
  · exact absurd h hay
  · rw [Nat.Coprime] at hax; simp [hax] at h
  · exact h

/-- Potential: `64 · #{a ∈ [1,n] : gcd a z ≠ 1} + z`. -/
def psi (n z : ℕ) : ℕ :=
  64 * ((List.range (n + 1)).filter (fun a => !Nat.beq a 0 && !Nat.beq (Nat.gcd a z) 1)).length + z

def predOk4B (n PB : ℕ) : Bool :=
  (List.range (n + 1)).all (fun x => nodupB (predOf4 n PB x) &&
    (predOf4 n PB x).all (fun y => Nat.ble 2 x && Nat.ble 1 y && Nat.ble y n && !Nat.beq y x &&
      domB n y x && Nat.blt (psi n y) (psi n x)))

/-- Everything the WLOG needs about one listed pair. -/
structure PairOk (n y x : ℕ) : Prop where
  two_le : 2 ≤ x
  one_le : 1 ≤ y
  le_n : y ≤ n
  ne : y ≠ x
  dom : ∀ a, 1 ≤ a → a ≤ n → a ≠ y → Nat.Coprime a x → Nat.Coprime a y
  lt : psi n y < psi n x

theorem predOf4_gt {n PB x : ℕ} (hx : n < x) : predOf4 n PB x = [] := by
  unfold predOf4; rw [if_neg (by simpa using hx)]

theorem pairOk_of {n PB : ℕ} (h : predOk4B n PB = true) {x y : ℕ} (hy : y ∈ predOf4 n PB x) :
    PairOk n y x := by
  by_cases hx : x ≤ n
  · simp only [predOk4B, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
      Bool.not_eq_true', Nat.blt_eq] at h
    obtain ⟨_, h2⟩ := h x (by omega)
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h2 y hy
    exact ⟨h1, h2, h3, by simpa [beq_eq'] using h4, domB_spec h5, h6⟩
  · rw [predOf4_gt (by omega)] at hy; simp at hy

theorem predOk4_of {n PB : ℕ} (h : predOk4B n PB = true) : PredOk4 (predOf4 n PB) := by
  intro x
  refine ⟨?_, fun hx => (pairOk_of h hx).ne rfl⟩
  by_cases hx : x ≤ n
  · simp only [predOk4B, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
    exact nodupB_spec (h x (by omega)).1
  · rw [predOf4_gt (by omega)]; exact List.nodup_nil

theorem good4_of_goT {n k f b D K PB : ℕ} {s : List ℕ} {A : List St}
    (hPT : predOk4B n PB = true) (hA : AllGood4 n k (predOf4 n PB) A)
    (h : (goT4 n k (predOf4 n PB) A f b D K s).isSome = true) : Good4 n k (predOf4 n PB) b D K := by
  cases hs : goT4 n k (predOf4 n PB) A f b D K s with
  | none => simp [hs] at h
  | some r => exact goT4_sound (predOk4_of hPT) hA f b D K s r hs

/-! ### The domination WLOG -/

theorem cyc_swap4 {n k : ℕ} {c : List ℕ} {x y : ℕ} (hc : CycOk n k c) (hx : x ∈ c) (hy : y ∉ c)
    (hp : PairOk n y x) : CycOk n k (c.map (fun z => if z = x then y else z)) := by
  obtain ⟨hlen, hnd, hrange, hcop⟩ := hc
  have hxy := hp.ne
  refine ⟨by simp [hlen], ?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    by_cases hax : a = x <;> by_cases hbx : b = x <;> simp only [hax, hbx, ite_true, ite_false] at hab
    · rw [hax, hbx]
    · exact absurd (hab ▸ hb) hy
    · exact absurd (hab ▸ ha) hy
    · exact hab
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    by_cases hwx : w = x
    · simp only [hwx, ite_true]; exact Finset.mem_Icc.2 ⟨hp.one_le, hp.le_n⟩
    · simp only [hwx, ite_false]; exact hrange w hw
  · intro i hi
    have h0 : (fun z => if z = x then y else z) 0 = 0 := by
      simp only; rw [ite_eq_right_iff.2 (by have := hp.two_le; omega)]
    rw [← h0, List.getD_map, List.getD_map]
    have hc' := hcop i hi
    -- membership of the two entries
    have hmem : ∀ j < k, c.getD j 0 ∈ c := fun j hj => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have ha := hmem i hi
    have hb := hmem ((i + 1) % k) (Nat.mod_lt _ (by omega))
    generalize c.getD i 0 = a at hc' ha ⊢
    generalize c.getD ((i + 1) % k) 0 = b at hc' hb ⊢
    have use : ∀ w ∈ c, Nat.Coprime w x → Nat.Coprime w y := fun w hw hwx => by
      have := Finset.mem_Icc.1 (hrange w hw)
      exact hp.dom w this.1 this.2 (fun h => hy (h ▸ hw)) hwx
    by_cases hax : a = x <;> by_cases hbx : b = x <;> simp only [hax, hbx, ite_true, ite_false]
    · rw [hax, hbx] at hc'
      have h1 : x = 1 := (Nat.coprime_self x).1 hc'
      have := hp.two_le; omega
    · rw [hax] at hc'; exact (use b hb hc'.symm).symm
    · rw [hbx] at hc'; exact use a ha hc'
    · exact hc'

theorem exists_cycle_of_dc4 {n k PB : ℕ} (hPB : predOk4B n PB = true)
    (h : Good4 n k (predOf4 n PB) (n - (f n + 1)) 0 0) :
    ∀ (s : ℕ) (E : Finset ℕ), E ⊆ Icc 1 n → E.card ≤ n - (f n + 1) → ∑ z ∈ E, psi n z = s →
      ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ E := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro E hE hcard hs
  by_cases hdc : DCf (predOf4 n PB) (fun z => (0 : ℕ).testBit z = true ∨ z ∈ E)
  · obtain ⟨c, hc, hcv⟩ := h E hcard (by simp) (by simp) hdc
    exact ⟨c, hc, fun x hx => (hcv x hx).2⟩
  · simp only [DCf, Nat.zero_testBit, Bool.false_eq_true, false_or, not_forall] at hdc
    obtain ⟨x, hxE, y, hyp, hyE⟩ := hdc
    have hp := pairOk_of hPB hyp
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

/-- A root certificate gives the cycle statement (any `n`). -/
theorem cycle_of_good4 {n k PB : ℕ} (hk : 0 < k) (hPB : predOk4B n PB = true)
    (h : Good4 n k (predOf4 n PB) (n - (f n + 1)) 0 0)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : (Icc 1 n \ B).card ≤ n - (f n + 1) := by
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hok, hv⟩ := exists_cycle_of_dc4 hPB h _ _ Finset.sdiff_subset hD rfl
  refine hasCycle_of_list hk hok (fun x hx => ?_)
  have hxI := hok.2.2.1 x hx
  have hxD := hv x hx
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)

end Erdos883
