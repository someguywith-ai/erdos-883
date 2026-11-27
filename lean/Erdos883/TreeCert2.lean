import Erdos883.TreeCert

/-!
# Search-tree certificates with domination pruning (agent L2)

**WLOG (domination).** Write `y ≺ x` (`precB y x`) for `0 < y`, `y ≠ x`, `y ∣ x^6`, and
(`x ∤ y^6` or `y < x`). If `y ∣ x^6` then every number coprime to `x` is coprime to `y`, so in a
cycle avoiding a deletion set we may replace `x` by `y`. Hence (`exists_cycle_of_dc`): if every
deletion set `E ⊆ [1,n]` with `|E| ≤ b` that is *down-closed* (`x ∈ E`, `y ≺ x`, `y ≤ n` ⟹ `y ∈ E`)
misses some `k`-cycle, then every deletion set of size `≤ b` does. The swap strictly decreases
`∑_{z ∈ E} φ z` (`phi_lt`, checked by `decide` for `n ≤ 53`).

**Checker.** `goT2` walks a preorder stream of nodes. A node is a cycle (base-64 code, as in
`TreeCert.lean`) avoiding the deleted set `D` (a bitmask). For each cycle vertex `x` not in the kept
set `K` (bitmask), in cycle order: `New = ({x} ∪ pred x) \ D`; if `New` meets `K` or `|New| > b`
there is no subtree (no down-closed `E` can take that branch), otherwise the child has budget
`b - |New|`, deleted set `D ∪ New` and kept set `K`; then `x` is added to `K`. A stream entry `0` is
a leaf whose state `(b, D, K)` is in an assumption list `A` (used to split certificates across
declarations; each assumed state is proved by its own declaration).
-/

namespace Erdos883

open Finset

/-! Fast kernel primitives (raw `Nat` operations, avoiding instance unfolding). -/

def tbF (m x : ℕ) : Bool := !Nat.beq (Nat.land 1 (Nat.shiftRight m x)) 0

theorem beq_eq' (a b : ℕ) : Nat.beq a b = (a == b) := by
  cases h : Nat.beq a b <;> cases h' : (a == b) <;> simp_all

theorem tbF_eq (m x : ℕ) : tbF m x = m.testBit x := by
  unfold tbF Nat.testBit
  rw [beq_eq']; rfl

theorem sl_eq (x : ℕ) : Nat.shiftLeft 1 x = 2 ^ x := by simp [Nat.one_shiftLeft]

/-- Duplicate-freeness via a bitmask accumulator. -/
def nodupF : ℕ → List ℕ → Bool
  | _, [] => true
  | acc, x :: xs => !tbF acc x && nodupF (Nat.lor acc (Nat.shiftLeft 1 x)) xs

theorem nodupF_spec : ∀ (acc : ℕ) (l : List ℕ), nodupF acc l = true →
    l.Nodup ∧ ∀ x ∈ l, acc.testBit x = false
  | _, [], _ => by simp
  | acc, x :: xs, h => by
    simp only [nodupF, Bool.and_eq_true, Bool.not_eq_true', tbF_eq] at h
    obtain ⟨h1, h2⟩ := nodupF_spec _ xs h.2
    have h2' : ∀ y ∈ xs, acc.testBit y = false ∧ y ≠ x := by
      intro y hy
      have := h2 y hy
      change (acc ||| Nat.shiftLeft 1 x).testBit y = false at this
      rw [Nat.testBit_or, sl_eq, Nat.testBit_two_pow, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at this
      exact ⟨this.1, fun h => this.2 h.symm⟩
    refine ⟨List.nodup_cons.2 ⟨fun hx => (h2' x hx).2 rfl, h1⟩, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact (h2' y hy).1

/-- Cyclically consecutive coprimality, the last element against `a0`. -/
def chainB (a0 : ℕ) : List ℕ → Bool
  | [] => true
  | [x] => Nat.beq (Nat.gcd x a0) 1
  | x :: y :: t => Nat.beq (Nat.gcd x y) 1 && chainB a0 (y :: t)

theorem chainB_spec (a0 : ℕ) : ∀ (l : List ℕ), chainB a0 l = true → ∀ i < l.length,
    Nat.Coprime (l.getD i 0) (if i + 1 < l.length then l.getD (i + 1) 0 else a0)
  | [], _, i, hi => by simp at hi
  | [x], h, i, hi => by
    simp only [chainB, beq_eq', beq_iff_eq] at h
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi; simpa using h
  | x :: y :: t, h, i, hi => by
    simp only [chainB, Bool.and_eq_true, beq_eq', beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := chainB_spec a0 (y :: t) h.2 i (by simp at hi ⊢; omega)
      simp only [List.getD_cons_succ, List.length_cons] at this ⊢
      by_cases hc : i + 1 < t.length + 1
      · rw [if_pos hc] at this; rw [if_pos (by omega)]; exact this
      · rw [if_neg hc] at this; rw [if_neg (by omega)]; exact this

/-- A fast Boolean version of `CycOk`. -/
def cycB2 (n k : ℕ) (c : List ℕ) : Bool :=
  Nat.beq c.length k && nodupF 0 c && c.all (fun x => Nat.ble 1 x && Nat.ble x n) &&
    chainB (c.headD 0) c

theorem cycB2_spec {n k : ℕ} {c : List ℕ} (h : cycB2 n k c = true) : CycOk n k c := by
  simp only [cycB2, Bool.and_eq_true, beq_eq', beq_iff_eq, List.all_eq_true,
    Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, (nodupF_spec 0 c h2).1, fun x hx => Finset.mem_Icc.2 (h3 x hx), fun i hi => ?_⟩
  have := chainB_spec _ c h4 i (by omega)
  subst h1
  split_ifs at this with hlt
  · rwa [Nat.mod_eq_of_lt hlt]
  · have : (i + 1) % c.length = 0 := by
      rw [show i + 1 = c.length by omega, Nat.mod_self]
    cases c with
    | nil => simp at hi
    | cons a l => rw [this]; simpa using ‹_›

def precB (y x : ℕ) : Bool := 0 < y && y != x && x ^ 6 % y == 0 && (y ^ 6 % x != 0 || y < x)

theorem precB_spec {y x : ℕ} (h : precB y x = true) : 0 < y ∧ y ≠ x ∧ y ∣ x ^ 6 := by
  simp only [precB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, Nat.dvd_of_mod_eq_zero h.1.2⟩

def predL (n x : ℕ) : List ℕ := (List.range (n + 1)).filter (fun y => precB y x)

theorem mem_predL {n x y : ℕ} : y ∈ predL n x ↔ y ≤ n ∧ precB y x = true := by
  simp [predL, List.mem_filter, List.mem_range, Nat.lt_succ_iff]

def maskOf : List ℕ → ℕ
  | [] => 0
  | y :: ys => Nat.lor (maskOf ys) (Nat.shiftLeft 1 y)

theorem testBit_maskOf : ∀ (l : List ℕ) (z : ℕ), (maskOf l).testBit z = true ↔ z ∈ l
  | [], z => by simp [maskOf]
  | y :: ys, z => by
    change (maskOf ys ||| Nat.shiftLeft 1 y).testBit z = true ↔ _
    rw [sl_eq, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, testBit_maskOf ys z,
      decide_eq_true_eq, List.mem_cons, eq_comm (a := y)]
    exact or_comm

/-- Down-closure of a set of vertices under `≺` (restricted to `[0,n]`). -/
def DC (n : ℕ) (S : ℕ → Prop) : Prop := ∀ x, S x → ∀ y, y ≤ n → precB y x = true → S y

def Good2 (n k b D K : ℕ) : Prop :=
  ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ E, D.testBit x = false) → (∀ x ∈ E, K.testBit x = false) →
    DC n (fun z => D.testBit z = true ∨ z ∈ E) →
    ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E

/-- A table of predecessor lists, `PT.getD x []` ⊆ `{y ≤ n | y ≺ x}`, duplicate-free. -/
def ptB (n : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | x, l :: ls => nodupB l && l.all (fun y => decide (y ≤ n) && precB y x) && ptB n (x + 1) ls

theorem ptB_spec {n : ℕ} : ∀ (i : ℕ) (PT : List (List ℕ)), ptB n i PT = true → ∀ x,
    (PT.getD x []).Nodup ∧ ∀ y ∈ PT.getD x [], y ≤ n ∧ precB y (x + i) = true
  | _, [], _, x => by simp
  | i, l :: ls, h, x => by
    simp only [ptB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases x with
    | zero => exact ⟨nodupB_spec h1, fun y hy => by simpa using h2 y hy⟩
    | succ x =>
      have := ptB_spec (i + 1) ls h3 x
      simp only [List.getD_cons_succ]
      refine ⟨this.1, fun y hy => ?_⟩
      have := this.2 y hy
      rw [show x + 1 + i = x + (i + 1) by omega]; exact this

def newL (PT : List (List ℕ)) (D x : ℕ) : List ℕ := (x :: PT.getD x []).filter (fun y => !tbF D y)

theorem newL_nodup {n : ℕ} {PT : List (List ℕ)} (hPT : ptB n 0 PT = true) (D x : ℕ) :
    (newL PT D x).Nodup := by
  have h := ptB_spec 0 PT hPT x
  refine List.Nodup.filter _ (List.nodup_cons.2 ⟨fun hx => ?_, h.1⟩)
  exact (precB_spec (h.2 x hx).2).2.1 rfl

def blocked (b K : ℕ) (nw : List ℕ) : Bool := nw.any (fun y => tbF K y) || Nat.blt b nw.length

def branch2 (PT : List (List ℕ)) (g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)) (b D : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List ℕ)
  | [], _, s => some s
  | x :: xs, K, s =>
    if tbF K x then branch2 PT g b D xs K s
    else if blocked b K (newL PT D x) then branch2 PT g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s
    else match g (b - (newL PT D x).length) (D ||| maskOf (newL PT D x)) K s with
      | none => none
      | some s' => branch2 PT g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s'

def nodeOk2 (n k D : ℕ) (c : List ℕ) : Bool := cycB2 n k c && c.all (fun x => !tbF D x)

theorem nodeOk2_spec {n k D : ℕ} {c : List ℕ} (h : nodeOk2 n k D c = true) :
    CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false := by
  simp only [nodeOk2, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨cycB2_spec h.1, fun x hx => by have := h.2 x hx; simpa [tbF_eq] using this⟩

abbrev St := ℕ × ℕ × ℕ

def memSt (b D K : ℕ) : List St → Bool
  | [] => false
  | a :: as => (Nat.beq a.1 b && Nat.beq a.2.1 D && Nat.beq a.2.2 K) || memSt b D K as

theorem memSt_spec {b D K : ℕ} : ∀ {A : List St}, memSt b D K A = true → (b, D, K) ∈ A
  | [], h => by simp [memSt] at h
  | a :: as, h => by
    simp only [memSt, Bool.or_eq_true, Bool.and_eq_true, beq_eq', beq_iff_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · obtain ⟨a1, a2, a3⟩ := a
      simp only at h1 h2 h3
      subst h1 h2 h3; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memSt_spec h)

def goT2 (n k : ℕ) (PT : List (List ℕ)) (A : List St) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, b, D, K, e :: s =>
    if Nat.beq e 0 then (if memSt b D K A then some s else none)
    else if nodeOk2 n k D (decodeCyc k e) then
      branch2 PT (goT2 n k PT A f) b D (decodeCyc k e) K s
    else none

/-- All assumed states are good. -/
def AllGood (n k : ℕ) : List St → Prop
  | [] => True
  | a :: as => Good2 n k a.1 a.2.1 a.2.2 ∧ AllGood n k as

theorem allGood_mem {n k : ℕ} : ∀ {A : List St}, AllGood n k A → ∀ a ∈ A, Good2 n k a.1 a.2.1 a.2.2
  | [], _, _, h => by simp at h
  | a :: as, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.1
    · exact allGood_mem h.2 b hb

/-- For `x ∈ E` and `E ∪ D` down-closed, `newL PT D x ⊆ E`. -/
theorem newL_sub {n D x : ℕ} {PT : List (List ℕ)} (hPT : ptB n 0 PT = true) {E : Finset ℕ}
    (hx : x ∈ E) (hdc : DC n (fun z => D.testBit z = true ∨ z ∈ E)) : ∀ y ∈ newL PT D x, y ∈ E := by
  intro y hy
  simp only [newL, List.mem_filter, List.mem_cons, Bool.not_eq_true'] at hy
  obtain ⟨hy1 | hy1, hy2⟩ := hy
  · exact hy1 ▸ hx
  · obtain ⟨hyn, hp⟩ := (ptB_spec 0 PT hPT x).2 y hy1
    rw [Nat.add_zero] at hp
    rcases hdc x (Or.inr hx) y hyn hp with h | h
    · simp [tbF_eq, h] at hy2
    · exact h

theorem branch2_sound {n k b D : ℕ} {PT : List (List ℕ)} (hPT : ptB n 0 PT = true)
    {g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)} (hg : ∀ b D K s r, g b D K s = some r → Good2 n k b D K) :
    ∀ (xs : List ℕ) (K : ℕ) (s r : List ℕ), branch2 PT g b D xs K s = some r →
      ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ E, D.testBit x = false) →
        (∀ x ∈ E, K.testBit x = false) → DC n (fun z => D.testBit z = true ∨ z ∈ E) →
        (∃ x ∈ xs, x ∈ E) → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E
  | [], _, _, _, _, _, _, _, _, _, hx => by simp at hx
  | x :: xs, K, s, r, h, E, hE, hD, hK, hdc, hx => by
    -- moving to the tail
    have tail : ∀ K' s', branch2 PT g b D xs K' s' = some r → (∀ z ∈ E, K'.testBit z = false) →
        x ∉ E → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E := by
      intro K' s' h' hK' hxE
      refine branch2_sound hPT hg xs K' s' r h' E hE hD hK' hdc ?_
      obtain ⟨y, hy, hyE⟩ := hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hyE hxE
      · exact ⟨y, hy, hyE⟩
    have hKx : ∀ z ∈ E, (K ||| 2 ^ x).testBit z = false → True := fun _ _ _ => trivial
    have hK2 : x ∉ E → ∀ z ∈ E, (Nat.lor K (Nat.shiftLeft 1 x)).testBit z = false := by
      intro hxE z hz
      change (K ||| Nat.shiftLeft 1 x).testBit z = false
      rw [sl_eq, Nat.testBit_or, Nat.testBit_two_pow, hK z hz]
      simp only [Bool.false_or, decide_eq_false_iff_not]
      rintro rfl; exact hxE hz
    have hsub : x ∈ E → ∀ y ∈ newL PT D x, y ∈ E := fun hxE => newL_sub hPT hxE hdc
    have hlen : x ∈ E → (newL PT D x).length ≤ E.card := fun hxE => by
      rw [← List.toFinset_card_of_nodup (newL_nodup hPT D x)]
      exact Finset.card_le_card (fun y hy => hsub hxE y (List.mem_toFinset.1 hy))
    simp only [branch2, tbF_eq] at h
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
        · set nw := newL PT D x with hnw
          have hnd : nw.Nodup := newL_nodup hPT D x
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
              intro a ha y hyn hp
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
              exact (key y).2 (hdc a ((key a).1 ha) y hyn hp))
          refine ⟨c, hc, fun z hz => ?_⟩
          obtain ⟨h1, h2⟩ := hcv z hz
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at h1
          refine ⟨h1.1, fun hzE => h2 (Finset.mem_sdiff.2 ⟨hzE, fun hzn => ?_⟩)⟩
          have := (testBit_maskOf nw z).2 (List.mem_toFinset.1 hzn)
          rw [h1.2] at this; exact absurd this (by decide)
        · exact tail _ s' h (hK2 hxE) hxE

theorem goT2_sound {n k : ℕ} {PT : List (List ℕ)} (hPT : ptB n 0 PT = true) {A : List St}
    (hA : AllGood n k A) :
    ∀ (f b D K : ℕ) (s r : List ℕ), goT2 n k PT A f b D K s = some r → Good2 n k b D K
  | 0, _, _, _, _, _, h => by simp [goT2] at h
  | _ + 1, _, _, _, [], _, h => by simp [goT2] at h
  | f + 1, b, D, K, e :: s, r, h => by
    simp only [goT2] at h
    split_ifs at h with h0 h1 h2
    · exact allGood_mem hA (b, D, K) (memSt_spec h1)
    · obtain ⟨hc, hcD⟩ := nodeOk2_spec h2
      intro E hE hD hK hdc
      by_cases hcE : ∀ x ∈ decodeCyc k e, x ∉ E
      · exact ⟨_, hc, fun x hx => ⟨hcD x hx, hcE x hx⟩⟩
      · push Not at hcE
        exact branch2_sound hPT (goT2_sound hPT hA f) _ K s r h E hE hD hK hdc hcE

theorem good2_of_goT {n k f b D K : ℕ} {PT : List (List ℕ)} {s : List ℕ} {A : List St}
    (hPT : ptB n 0 PT = true) (hA : AllGood n k A)
    (h : (goT2 n k PT A f b D K s).isSome = true) : Good2 n k b D K := by
  cases hs : goT2 n k PT A f b D K s with
  | none => simp [hs] at h
  | some r => exact goT2_sound hPT hA f b D K s r hs

/-! ### The domination WLOG -/

/-- Potential: 64 · (number of primes `< 64` dividing `z`) + `z`. -/
def phi (z : ℕ) : ℕ :=
  64 * ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].filter
    (fun p => z % p == 0)).length + z

theorem phi_lt_table : ∀ x < 54, ∀ y < 54, precB y x = true → phi y < phi x := by
  decide +kernel

theorem cyc_swap {n k : ℕ} {c : List ℕ} {x y : ℕ} (hc : CycOk n k c) (hx : x ∈ c) (hy : y ∉ c)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (hxy : y ≠ x) (hdvd : y ∣ x ^ 6) :
    CycOk n k (c.map (fun z => if z = x then y else z)) := by
  obtain ⟨hlen, hnd, hrange, hcop⟩ := hc
  have hx1 : 1 ≤ x := (Finset.mem_Icc.1 (hrange x hx)).1
  have hcopy : ∀ a, Nat.Coprime a x → Nat.Coprime a y :=
    fun a h => Nat.Coprime.coprime_dvd_right hdvd (Nat.Coprime.pow_right 6 h)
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
    · simp only [hwx, ite_true]; exact Finset.mem_Icc.2 ⟨hy1, hyn⟩
    · simp only [hwx, ite_false]; exact hrange w hw
  · intro i hi
    have h0 : (fun z => if z = x then y else z) 0 = 0 := by
      simp only; rw [ite_eq_right_iff.2 (by omega)]
    rw [← h0, List.getD_map, List.getD_map]
    have hc' := hcop i hi
    generalize c.getD i 0 = a at hc' ⊢
    generalize c.getD ((i + 1) % k) 0 = b at hc' ⊢
    by_cases hax : a = x <;> by_cases hbx : b = x <;> simp only [hax, hbx, ite_true, ite_false]
    · rw [hax, hbx] at hc'
      have h1 : x = 1 := (Nat.coprime_self x).1 hc'
      rw [h1] at hdvd hxy
      exact absurd (Nat.eq_one_of_dvd_one (by simpa using hdvd)) hxy
    · rw [hax] at hc'; exact (hcopy b hc'.symm).symm
    · rw [hbx] at hc'; exact hcopy a hc'
    · exact hc'

theorem exists_cycle_of_dc {n k : ℕ} (hn : n ≤ 53) (h : Good2 n k (n - (f n + 1)) 0 0) :
    ∀ (s : ℕ) (E : Finset ℕ), E ⊆ Icc 1 n → E.card ≤ n - (f n + 1) → ∑ z ∈ E, phi z = s →
      ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ E := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro E hE hcard hs
  by_cases hdc : DC n (fun z => (0 : ℕ).testBit z = true ∨ z ∈ E)
  · obtain ⟨c, hc, hcv⟩ := h E hcard (by simp) (by simp) hdc
    exact ⟨c, hc, fun x hx => (hcv x hx).2⟩
  · simp only [DC, Nat.zero_testBit, Bool.false_eq_true, false_or, not_forall] at hdc
    obtain ⟨x, hxE, y, hyn, hp, hyE⟩ := hdc
    obtain ⟨hy0, hyx, hdvd⟩ := precB_spec hp
    have hxn : x ≤ n := (Finset.mem_Icc.1 (hE hxE)).2
    have hyE' : y ∉ E.erase x := fun h => hyE (Finset.mem_of_mem_erase h)
    set E' := insert y (E.erase x) with hE'
    have hlt : phi y < phi x := phi_lt_table x (by omega) y (by omega) hp
    have hsum : ∑ z ∈ E', phi z < s := by
      rw [hE', Finset.sum_insert hyE', ← hs, ← Finset.sum_erase_add E phi hxE]
      omega
    obtain ⟨c, hc, hcv⟩ := ih _ hsum E'
      (by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_Icc.2 ⟨hy0, hyn⟩
        · exact hE (Finset.mem_of_mem_erase hz))
      (by rw [Finset.card_insert_of_notMem hyE', Finset.card_erase_of_mem hxE]
          have : 0 < E.card := Finset.card_pos.2 ⟨x, hxE⟩
          omega)
      rfl
    have hyc : y ∉ c := fun h => hcv y h (Finset.mem_insert_self _ _)
    by_cases hxc : x ∈ c
    · refine ⟨_, cyc_swap hc hxc hyc hy0 hyn hyx hdvd, fun z hz hzE => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      by_cases hwx : w = x
      · simp only [hwx, ite_true] at hzE; exact hyE hzE
      · simp only [hwx, ite_false] at hzE
        exact hcv w hw (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hwx, hzE⟩))
    · refine ⟨c, hc, fun z hz hzE => ?_⟩
      have hzx : z ≠ x := fun h => hxc (h ▸ hz)
      exact hcv z hz (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzx, hzE⟩))

/-- A root certificate gives the cycle statement. -/
theorem cycle_of_good2 {n k : ℕ} (hk : 0 < k) (hn : n ≤ 53) (h : Good2 n k (n - (f n + 1)) 0 0)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : (Icc 1 n \ B).card ≤ n - (f n + 1) := by
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hok, hv⟩ := exists_cycle_of_dc hn h _ _ Finset.sdiff_subset hD rfl
  refine hasCycle_of_list hk hok (fun x hx => ?_)
  have hxI := hok.2.2.1 x hx
  have hxD := hv x hx
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)

end Erdos883
