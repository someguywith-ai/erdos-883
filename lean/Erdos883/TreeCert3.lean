import Erdos883.TreeCert2

/-!
# Faster node test for the search-tree checker (agent L2)

Same checker as `goT2` (`TreeCert2.lean`), but the cycle test is fused into a single pass
(`chk`: range, duplicate-freeness, avoidance of `D` and consecutive coprimality), which is
cheaper to evaluate in the kernel. Soundness: `good3_of_goT`.
-/

namespace Erdos883

theorem decodeCyc_length : ∀ (k e : ℕ), (decodeCyc k e).length = k
  | 0, _ => rfl
  | k + 1, e => by simp [decodeCyc, decodeCyc_length k (e / 64)]

/-- One pass over the rest of a cycle: `prev` is the previous vertex, `seen` the mask of vertices
seen so far, `first` the first vertex. -/
def chk (n D first : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], prev, _ => Nat.beq (Nat.gcd prev first) 1
  | x :: xs, prev, seen =>
    Nat.ble 1 x && Nat.ble x n && !tbF seen x && !tbF D x && Nat.beq (Nat.gcd prev x) 1 &&
      chk n D first xs x (Nat.lor seen (Nat.shiftLeft 1 x))

theorem chk_spec {n D first : ℕ} : ∀ (l : List ℕ) (prev seen : ℕ), chk n D first l prev seen = true →
    (∀ x ∈ l, (1 ≤ x ∧ x ≤ n ∧ D.testBit x = false) ∧ seen.testBit x = false) ∧ l.Nodup ∧
      chainB first (prev :: l) = true
  | [], prev, seen, h => by
    simp only [chk] at h
    simp [chainB, h]
  | x :: xs, prev, seen, h => by
    simp only [chk, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, tbF_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨ih1, ih2, ih3⟩ := chk_spec xs x _ h6
    have hs : ∀ y ∈ xs, seen.testBit y = false ∧ y ≠ x := by
      intro y hy
      have := (ih1 y hy).2
      change (seen ||| Nat.shiftLeft 1 x).testBit y = false at this
      rw [Nat.testBit_or, sl_eq, Nat.testBit_two_pow, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at this
      exact ⟨this.1, fun h => this.2 h.symm⟩
    refine ⟨fun y hy => ?_, List.nodup_cons.2 ⟨fun hx => (hs x hx).2 rfl, ih2⟩, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨⟨h1, h2, h4⟩, h3⟩
      · exact ⟨(ih1 y hy).1, (hs y hy).1⟩
    · simp only [chainB, Bool.and_eq_true, ih3, and_true]
      exact h5

def nodeOk3 (n k D e : ℕ) : Bool :=
  match decodeCyc k e with
  | [] => false
  | x0 :: rest => Nat.ble 1 x0 && Nat.ble x0 n && !tbF D x0 && chk n D x0 rest x0 (Nat.shiftLeft 1 x0)

theorem nodeOk3_spec {n k D e : ℕ} (h : nodeOk3 n k D e = true) :
    CycOk n k (decodeCyc k e) ∧ ∀ x ∈ decodeCyc k e, D.testBit x = false := by
  have hlen := decodeCyc_length k e
  unfold nodeOk3 at h
  generalize decodeCyc k e = c at h hlen ⊢
  cases c with
  | nil => simp at h
  | cons x0 rest =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, tbF_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨r1, r2, r3⟩ := chk_spec rest x0 _ h4
    have hx0 : ∀ y ∈ rest, y ≠ x0 := by
      intro y hy
      have := (r1 y hy).2
      rw [sl_eq, Nat.testBit_two_pow, decide_eq_false_iff_not] at this
      exact fun h => this h.symm
    have hmem : ∀ x ∈ x0 :: rest, 1 ≤ x ∧ x ≤ n ∧ D.testBit x = false := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h1, h2, h3⟩
      · exact (r1 x hx).1
    refine ⟨⟨hlen, List.nodup_cons.2 ⟨fun h => hx0 x0 h rfl, r2⟩,
      fun x hx => Finset.mem_Icc.2 ⟨(hmem x hx).1, (hmem x hx).2.1⟩, fun i hi => ?_⟩,
      fun x hx => (hmem x hx).2.2⟩
    have := chainB_spec x0 (x0 :: rest) r3 i (by omega)
    subst hlen
    split_ifs at this with hlt
    · rwa [Nat.mod_eq_of_lt hlt]
    · rw [show (i + 1) % (x0 :: rest).length = 0 by
        rw [show i + 1 = (x0 :: rest).length by omega, Nat.mod_self]]
      simpa using this


/-! ### Predecessor lists from one big number (cheap lookup) -/

/-- The predecessor function is sound: duplicate-free lists of `≺`-predecessors in `[0,n]`. -/
def PredOk (n : ℕ) (pf : ℕ → List ℕ) : Prop :=
  ∀ x, (pf x).Nodup ∧ ∀ y ∈ pf x, y ≤ n ∧ precB y x = true

/-- Base-64 digits until the first zero digit. -/
def decodeZ : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, v => if Nat.beq v 0 then [] else Nat.land v 63 :: decodeZ f (Nat.shiftRight v 6)

/-- Predecessor list of `x` stored in the 256-bit slot `x` of `PB` (empty for `x > n`). -/
def predOf (n PB x : ℕ) : List ℕ :=
  if Nat.ble x n then decodeZ 42 (Nat.land (Nat.shiftRight PB (Nat.mul 256 x)) (Nat.sub (Nat.shiftLeft 1 256) 1))
  else []

def predOkB (n PB : ℕ) : Bool :=
  (List.range (n + 1)).all (fun x => nodupB (predOf n PB x) &&
    (predOf n PB x).all (fun y => Nat.ble y n && precB y x))

theorem predOk_of {n PB : ℕ} (h : predOkB n PB = true) : PredOk n (predOf n PB) := by
  intro x
  by_cases hx : x ≤ n
  · simp only [predOkB, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h x (by omega)
    exact ⟨nodupB_spec h1, h2⟩
  · have : predOf n PB x = [] := by
      unfold predOf; rw [if_neg (by simpa using hx)]
    simp [this]

def newL3 (pf : ℕ → List ℕ) (D x : ℕ) : List ℕ := (x :: pf x).filter (fun y => !tbF D y)

theorem newL3_nodup {n : ℕ} {pf : ℕ → List ℕ} (hPT : PredOk n pf) (D x : ℕ) :
    (newL3 pf D x).Nodup := by
  have h := hPT x
  refine List.Nodup.filter _ (List.nodup_cons.2 ⟨fun hx => ?_, h.1⟩)
  exact (precB_spec (h.2 x hx).2).2.1 rfl


def branch3 (pf : ℕ → List ℕ) (g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)) (b D : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List ℕ)
  | [], _, s => some s
  | x :: xs, K, s =>
    if tbF K x then branch3 pf g b D xs K s
    else if blocked b K (newL3 pf D x) then branch3 pf g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s
    else match g (b - (newL3 pf D x).length) (D ||| maskOf (newL3 pf D x)) K s with
      | none => none
      | some s' => branch3 pf g b D xs (Nat.lor K (Nat.shiftLeft 1 x)) s'


theorem newL3_sub {n D x : ℕ} {pf : ℕ → List ℕ} (hPT : PredOk n pf) {E : Finset ℕ}
    (hx : x ∈ E) (hdc : DC n (fun z => D.testBit z = true ∨ z ∈ E)) : ∀ y ∈ newL3 pf D x, y ∈ E := by
  intro y hy
  simp only [newL3, List.mem_filter, List.mem_cons, Bool.not_eq_true'] at hy
  obtain ⟨hy1 | hy1, hy2⟩ := hy
  · exact hy1 ▸ hx
  · obtain ⟨hyn, hp⟩ := (hPT x).2 y hy1
    rcases hdc x (Or.inr hx) y hyn hp with h | h
    · simp [tbF_eq, h] at hy2
    · exact h

theorem branch3_sound {n k b D : ℕ} {pf : ℕ → List ℕ} (hPT : PredOk n pf)
    {g : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)} (hg : ∀ b D K s r, g b D K s = some r → Good2 n k b D K) :
    ∀ (xs : List ℕ) (K : ℕ) (s r : List ℕ), branch3 pf g b D xs K s = some r →
      ∀ E : Finset ℕ, E.card ≤ b → (∀ x ∈ E, D.testBit x = false) →
        (∀ x ∈ E, K.testBit x = false) → DC n (fun z => D.testBit z = true ∨ z ∈ E) →
        (∃ x ∈ xs, x ∈ E) → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E
  | [], _, _, _, _, _, _, _, _, _, hx => by simp at hx
  | x :: xs, K, s, r, h, E, hE, hD, hK, hdc, hx => by
    -- moving to the tail
    have tail : ∀ K' s', branch3 pf g b D xs K' s' = some r → (∀ z ∈ E, K'.testBit z = false) →
        x ∉ E → ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, D.testBit x = false ∧ x ∉ E := by
      intro K' s' h' hK' hxE
      refine branch3_sound hPT hg xs K' s' r h' E hE hD hK' hdc ?_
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
    have hsub : x ∈ E → ∀ y ∈ newL3 pf D x, y ∈ E := fun hxE => newL3_sub hPT hxE hdc
    have hlen : x ∈ E → (newL3 pf D x).length ≤ E.card := fun hxE => by
      rw [← List.toFinset_card_of_nodup (newL3_nodup hPT D x)]
      exact Finset.card_le_card (fun y hy => hsub hxE y (List.mem_toFinset.1 hy))
    simp only [branch3, tbF_eq] at h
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
        · set nw := newL3 pf D x with hnw
          have hnd : nw.Nodup := newL3_nodup hPT D x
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


def goT3 (n k : ℕ) (PB : ℕ) (A : List St) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, b, D, K, e :: s =>
    if Nat.beq e 0 then (if memSt b D K A then some s else none)
    else if nodeOk3 n k D e then
      branch3 (predOf n PB) (goT3 n k PB A f) b D (decodeCyc k e) K s
    else none

theorem goT3_sound {n k : ℕ} {PB : ℕ} (hPT : predOkB n PB = true) {A : List St}
    (hA : AllGood n k A) :
    ∀ (f b D K : ℕ) (s r : List ℕ), goT3 n k PB A f b D K s = some r → Good2 n k b D K
  | 0, _, _, _, _, _, h => by simp [goT3] at h
  | _ + 1, _, _, _, [], _, h => by simp [goT3] at h
  | f + 1, b, D, K, e :: s, r, h => by
    simp only [goT3] at h
    split_ifs at h with h0 h1 h2
    · exact allGood_mem hA (b, D, K) (memSt_spec h1)
    · obtain ⟨hc, hcD⟩ := nodeOk3_spec h2
      intro E hE hD hK hdc
      by_cases hcE : ∀ x ∈ decodeCyc k e, x ∉ E
      · exact ⟨_, hc, fun x hx => ⟨hcD x hx, hcE x hx⟩⟩
      · push Not at hcE
        exact branch3_sound (predOk_of hPT) (goT3_sound hPT hA f) _ K s r h E hE hD hK hdc hcE

theorem good3_of_goT {n k f b D K : ℕ} {PB : ℕ} {s : List ℕ} {A : List St}
    (hPT : predOkB n PB = true) (hA : AllGood n k A)
    (h : (goT3 n k PB A f b D K s).isSome = true) : Good2 n k b D K := by
  cases hs : goT3 n k PB A f b D K s with
  | none => simp [hs] at h
  | some r => exact goT3_sound hPT hA f b D K s r hs

end Erdos883
