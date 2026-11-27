import Erdos883.TreeCert4

/-!
# Base-128 variant of the graph-domination checker (agent L7)

Same as `TreeCert4.lean`, but cycles are coded in base 128 and predecessor lists use 7-bit digits
in 1024-bit slots, so vertices up to `127` (i.e. `n ≤ 127`) are allowed. The WLOG
(`exists_cycle_of_dcG`) is stated for an arbitrary predecessor function whose pairs are all
verified dominations (`PairOk`).
-/

namespace Erdos883

open Finset

def decodeCyc7 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, x => x % 128 :: decodeCyc7 j (x / 128)

theorem decodeCyc7_length : ∀ (k e : ℕ), (decodeCyc7 k e).length = k
  | 0, _ => rfl
  | k + 1, e => by simp [decodeCyc7, decodeCyc7_length k (e / 128)]

def nodeOk5 (n k D e : ℕ) : Bool :=
  match decodeCyc7 k e with
  | [] => false
  | x0 :: rest => Nat.ble 1 x0 && Nat.ble x0 n && !tbF D x0 && chk n D x0 rest x0 (Nat.shiftLeft 1 x0)

theorem nodeOk5_spec {n k D e : ℕ} (h : nodeOk5 n k D e = true) :
    CycOk n k (decodeCyc7 k e) ∧ ∀ x ∈ decodeCyc7 k e, D.testBit x = false := by
  have hlen := decodeCyc7_length k e
  unfold nodeOk5 at h
  generalize decodeCyc7 k e = c at h hlen ⊢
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

def goT5 (n k : ℕ) (pf : ℕ → List ℕ) (A : List St) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, b, D, K, e :: s =>
    if Nat.beq e 0 then (if memSt b D K A then some s else none)
    else if nodeOk5 n k D e then
      branch4 pf (goT5 n k pf A f) b D (decodeCyc7 k e) K s
    else none

theorem goT5_sound {n k : ℕ} {pf : ℕ → List ℕ} (hPT : PredOk4 pf) {A : List St}
    (hA : AllGood4 n k pf A) :
    ∀ (f b D K : ℕ) (s r : List ℕ), goT5 n k pf A f b D K s = some r → Good4 n k pf b D K
  | 0, _, _, _, _, _, h => by simp [goT5] at h
  | _ + 1, _, _, _, [], _, h => by simp [goT5] at h
  | f + 1, b, D, K, e :: s, r, h => by
    simp only [goT5] at h
    split_ifs at h with h0 h1 h2
    · exact allGood4_mem hA (b, D, K) (memSt_spec h1)
    · obtain ⟨hc, hcD⟩ := nodeOk5_spec h2
      intro E hE hD hK hdc
      by_cases hcE : ∀ x ∈ decodeCyc7 k e, x ∉ E
      · exact ⟨_, hc, fun x hx => ⟨hcD x hx, hcE x hx⟩⟩
      · push Not at hcE
        exact branch4_sound hPT (goT5_sound hPT hA f) _ K s r h E hE hD hK hdc hcE

/-! ### Predecessor table with 7-bit digits -/

def decodeZ7 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, v => if Nat.beq v 0 then [] else Nat.land v 127 :: decodeZ7 f (Nat.shiftRight v 7)

def predOf5 (n PB x : ℕ) : List ℕ :=
  if Nat.ble x n then
    decodeZ7 146 (Nat.land (Nat.shiftRight PB (Nat.mul 1024 x)) (Nat.sub (Nat.shiftLeft 1 1024) 1))
  else []

def predOk5B (n PB : ℕ) : Bool :=
  (List.range (n + 1)).all (fun x => nodupB (predOf5 n PB x) &&
    (predOf5 n PB x).all (fun y => Nat.ble 2 x && Nat.ble 1 y && Nat.ble y n && !Nat.beq y x &&
      domB n y x && Nat.blt (psi n y) (psi n x)))

theorem predOf5_gt {n PB x : ℕ} (hx : n < x) : predOf5 n PB x = [] := by
  unfold predOf5; rw [if_neg (by simpa using hx)]

theorem pairOk_of5 {n PB : ℕ} (h : predOk5B n PB = true) {x y : ℕ} (hy : y ∈ predOf5 n PB x) :
    PairOk n y x := by
  by_cases hx : x ≤ n
  · simp only [predOk5B, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
      Bool.not_eq_true', Nat.blt_eq] at h
    obtain ⟨_, h2⟩ := h x (by omega)
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h2 y hy
    exact ⟨h1, h2, h3, by simpa [beq_eq'] using h4, domB_spec h5, h6⟩
  · rw [predOf5_gt (by omega)] at hy; simp at hy

theorem predOk5_of {n PB : ℕ} (h : predOk5B n PB = true) : PredOk4 (predOf5 n PB) := by
  intro x
  refine ⟨?_, fun hx => (pairOk_of5 h hx).ne rfl⟩
  by_cases hx : x ≤ n
  · simp only [predOk5B, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
    exact nodupB_spec (h x (by omega)).1
  · rw [predOf5_gt (by omega)]; exact List.nodup_nil

theorem good5_of_goT {n k f b D K PB : ℕ} {s : List ℕ} {A : List St}
    (hPT : predOk5B n PB = true) (hA : AllGood4 n k (predOf5 n PB) A)
    (h : (goT5 n k (predOf5 n PB) A f b D K s).isSome = true) : Good4 n k (predOf5 n PB) b D K := by
  cases hs : goT5 n k (predOf5 n PB) A f b D K s with
  | none => simp [hs] at h
  | some r => exact goT5_sound (predOk5_of hPT) hA f b D K s r hs

/-! ### The domination WLOG for an arbitrary verified predecessor function -/

theorem exists_cycle_of_dcG {n k : ℕ} {pf : ℕ → List ℕ} (hpair : ∀ x y, y ∈ pf x → PairOk n y x)
    (h : Good4 n k pf (n - (f n + 1)) 0 0) :
    ∀ (s : ℕ) (E : Finset ℕ), E ⊆ Icc 1 n → E.card ≤ n - (f n + 1) → ∑ z ∈ E, psi n z = s →
      ∃ c : List ℕ, CycOk n k c ∧ ∀ x ∈ c, x ∉ E := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro E hE hcard hs
  by_cases hdc : DCf pf (fun z => (0 : ℕ).testBit z = true ∨ z ∈ E)
  · obtain ⟨c, hc, hcv⟩ := h E hcard (by simp) (by simp) hdc
    exact ⟨c, hc, fun x hx => (hcv x hx).2⟩
  · simp only [DCf, Nat.zero_testBit, Bool.false_eq_true, false_or, not_forall] at hdc
    obtain ⟨x, hxE, y, hyp, hyE⟩ := hdc
    have hp := hpair x y hyp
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

theorem cycle_of_goodG {n k : ℕ} {pf : ℕ → List ℕ} (hk : 0 < k)
    (hpair : ∀ x y, y ∈ pf x → PairOk n y x) (h : Good4 n k pf (n - (f n + 1)) 0 0)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := f n + 1) (by omega)
  have hBI : B ⊆ Icc 1 n := hBA.trans hA
  have hD : (Icc 1 n \ B).card ≤ n - (f n + 1) := by
    rw [Finset.card_sdiff_of_subset hBI, Nat.card_Icc, hB]; omega
  obtain ⟨c, hok, hv⟩ := exists_cycle_of_dcG hpair h _ _ Finset.sdiff_subset hD rfl
  refine hasCycle_of_list hk hok (fun x hx => ?_)
  have hxI := hok.2.2.1 x hx
  have hxD := hv x hx
  rw [Finset.mem_sdiff, not_and, not_not] at hxD
  exact hBA (hxD hxI)

theorem cycle_of_good5 {n k PB : ℕ} (hk : 0 < k) (hPB : predOk5B n PB = true)
    (h : Good4 n k (predOf5 n PB) (n - (f n + 1)) 0 0)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (hc : f n < A.card) : HasCycle A k :=
  cycle_of_goodG hk (fun _ _ hy => pairOk_of5 hPB hy) h A hA hc

end Erdos883
