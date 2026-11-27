import Erdos883.SieveW

/-!
# Asymptotic certificate, ingredient (i): CRT-atom counting (L14)

Let `P31 = {5,7,11,13,17,19,23,29,31}` and, for `x`, `sig x = {p ∈ P31 : p ∣ x}`.
For a family `F` of subsets of `P31` we count `#{x ∈ [1,n] : P x ∧ sig x ∈ F}` for the unit class
`Uc` (`x ≡ ±1 mod 6`) and the class `Tc` (`x ≡ 3 mod 6`).

* `cntF_eq`      : exact Möbius identity `count = ∑_{T ⊆ P31} c_T(F) · #{x ≤ n : P x, ∏T ∣ x}`.
* `cntF_err`     : `|count − M · mass F| ≤ B · L1 F` whenever every `|#{P, ∏T ∣ x} − M/∏T| ≤ B`
                   (any family; up-closedness is not needed).
* `crt_units`, `crt_T` : the per-term errors `2/3` and `1/2` (L4's `err_uc`, `err_tc`).
* `L1_thrFam_le` : **the L1 constant**: for every threshold family `{S ⊆ P31 : ρ(S) ≤ t}`,
                   `∑_T |c_T| ≤ 799` (kernel-checked over all 512 thresholds, `decide +kernel`).
* `crt_units_thr` : `|#{x ≤ n unit : ρ31(sig x) ≤ t} − (n/3)·mass| ≤ 533`,
  `crt_T_thr`     : `|#{x ≤ n, x ≡ 3 (6) : ρ31(sig x) ≤ t} − (n/6)·mass| ≤ 400`.
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve

/-! ## 1. The prime set and signatures -/

/-- The primes `5 … 31`. -/
def ps31 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- `P31 = {5,7,11,13,17,19,23,29,31}`. -/
def P31 : Finset ℕ := ps31.toFinset

theorem ps31_nodup : ps31.Nodup := by decide

theorem P31_prime : ∀ p ∈ P31, p.Prime := by
  intro p hp
  simp only [P31, ps31, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
    mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem P31_ge5 : ∀ p ∈ P31, 5 ≤ p := by
  intro p hp
  simp only [P31, ps31, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
    mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The signature of `x`: the primes of `P31` dividing `x`. -/
def sig (x : ℕ) : Finset ℕ := P31.filter (· ∣ x)

theorem sig_subset (x : ℕ) : sig x ⊆ P31 := filter_subset _ _

theorem subset_sig_iff {T : Finset ℕ} (hT : T ⊆ P31) (x : ℕ) :
    T ⊆ sig x ↔ (∏ p ∈ T, p) ∣ x := by
  constructor
  · intro h
    exact prod_primes_dvd T (fun p hp => ⟨P31_prime p (hT hp), (mem_filter.1 (h hp)).2⟩)
  · intro h p hp
    exact mem_filter.2 ⟨hT hp, dvd_trans (dvd_prod_of_mem _ hp) h⟩

/-! ## 2. Möbius coefficients on the Boolean lattice -/

/-- `c_T(g) = ∑_{S ⊆ T} (-1)^{|T|-|S|} g S`. -/
def mobC (g : Finset ℕ → ℤ) (T : Finset ℕ) : ℤ :=
  ∑ S ∈ T.powerset, (-1) ^ (T.card - S.card) * g S

theorem mobC_insert (g : Finset ℕ → ℤ) {p : ℕ} {T : Finset ℕ} (hp : p ∉ T) :
    mobC g (insert p T) = mobC (fun S => g (insert p S)) T - mobC g T := by
  unfold mobC
  rw [sum_powerset_insert hp]
  have h1 : ∀ S ∈ T.powerset, (-1:ℤ) ^ ((insert p T).card - S.card) * g S =
      -((-1) ^ (T.card - S.card) * g S) := by
    intro S hS
    rw [mem_powerset] at hS
    rw [card_insert_of_notMem hp]
    have := card_le_card hS
    rw [show T.card + 1 - S.card = (T.card - S.card) + 1 by omega, pow_succ]
    ring
  have h2 : ∀ S ∈ T.powerset, (-1:ℤ) ^ ((insert p T).card - (insert p S).card) * g (insert p S) =
      (-1) ^ (T.card - S.card) * g (insert p S) := by
    intro S hS
    rw [mem_powerset] at hS
    have hpS : p ∉ S := fun h => hp (hS h)
    rw [card_insert_of_notMem hp, card_insert_of_notMem hpS]
    congr 2
    omega
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_neg_distrib]
  ring

theorem mobC_congr {g g' : Finset ℕ → ℤ} {T : Finset ℕ} (h : ∀ S ⊆ T, g S = g' S) :
    mobC g T = mobC g' T := by
  unfold mobC
  exact sum_congr rfl (fun S hS => by rw [h S (mem_powerset.1 hS)])

/-- Möbius inversion: `∑_{T ⊆ R} c_T(g) = g R`. -/
theorem sum_mobC (g : Finset ℕ → ℤ) (R : Finset ℕ) : ∑ T ∈ R.powerset, mobC g T = g R := by
  induction R using Finset.induction_on generalizing g with
  | empty => simp [mobC]
  | insert p R hp ih =>
    rw [sum_powerset_insert hp]
    have : ∀ T ∈ R.powerset, mobC g (insert p T) = mobC (fun S => g (insert p S)) T - mobC g T :=
      fun T hT => mobC_insert g (fun h => hp (mem_powerset.1 hT h))
    rw [sum_congr rfl this, sum_sub_distrib, ih, ih]
    ring

/-- Weighted inversion (main term): `∑_T c_T ∏_{p∈T} a_p = ∑_S g S ∏_{p∈S} a_p ∏_{p∈R∖S} (1-a_p)`. -/
theorem sum_mobC_mul (g : Finset ℕ → ℤ) (a : ℕ → ℚ) (R : Finset ℕ) :
    ∑ T ∈ R.powerset, (mobC g T : ℚ) * ∏ p ∈ T, a p =
      ∑ S ∈ R.powerset, (g S : ℚ) * ((∏ p ∈ S, a p) * ∏ p ∈ R \ S, (1 - a p)) := by
  induction R using Finset.induction_on generalizing g with
  | empty => simp [mobC]
  | insert p R hp ih =>
    rw [sum_powerset_insert hp, sum_powerset_insert hp]
    have e1 : ∀ T ∈ R.powerset, (mobC g (insert p T) : ℚ) * ∏ q ∈ insert p T, a q =
        a p * ((mobC (fun S => g (insert p S)) T : ℚ) * ∏ q ∈ T, a q) -
          a p * ((mobC g T : ℚ) * ∏ q ∈ T, a q) := by
      intro T hT
      have hpT : p ∉ T := fun h => hp (mem_powerset.1 hT h)
      rw [mobC_insert g hpT, prod_insert hpT]
      push_cast
      ring
    have e2 : ∀ S ∈ R.powerset, (g S : ℚ) * ((∏ q ∈ S, a q) * ∏ q ∈ insert p R \ S, (1 - a q)) =
        (1 - a p) * ((g S : ℚ) * ((∏ q ∈ S, a q) * ∏ q ∈ R \ S, (1 - a q))) := by
      intro S hS
      have hpS : p ∉ S := fun h => hp (mem_powerset.1 hS h)
      rw [insert_sdiff_of_notMem _ hpS, prod_insert (fun h => hp (mem_sdiff.1 h).1)]
      ring
    have e3 : ∀ S ∈ R.powerset, (g (insert p S) : ℚ) *
        ((∏ q ∈ insert p S, a q) * ∏ q ∈ insert p R \ insert p S, (1 - a q)) =
        a p * ((g (insert p S) : ℚ) * ((∏ q ∈ S, a q) * ∏ q ∈ R \ S, (1 - a q))) := by
      intro S hS
      have hpS : p ∉ S := fun h => hp (mem_powerset.1 hS h)
      have hsd : insert p R \ insert p S = R \ S := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, fun h => h.elim (fun h' => hp (h' ▸ h1)) h2⟩
      rw [hsd, prod_insert hpS]
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, ← mul_sum, ih g, ih (fun S => g (insert p S))]
    ring

/-! ## 3. The counting identity and the error bound -/

/-- Indicator of a family. -/
def ind (F : Finset (Finset ℕ)) (S : Finset ℕ) : ℤ := if S ∈ F then 1 else 0

/-- `#{x ∈ [1,n] : P x ∧ sig x ∈ F}`. -/
def cntF (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (F : Finset (Finset ℕ)) : ℕ :=
  #{x ∈ Icc 1 n | P x ∧ sig x ∈ F}

/-- The model density of a signature: `∏_{p∈S} 1/p · ∏_{p ∈ P31∖S} (1 - 1/p)`. -/
def dens (S : Finset ℕ) : ℚ := (∏ p ∈ S, (1 / (p:ℚ))) * ∏ p ∈ P31 \ S, (1 - 1 / (p:ℚ))

/-- Model mass of a family. -/
def mass (F : Finset (Finset ℕ)) : ℚ := ∑ S ∈ P31.powerset, (ind F S : ℚ) * dens S

/-- The L1 norm of the Möbius coefficients: `∑_{T ⊆ P31} |c_T(F)|`. -/
def L1 (F : Finset (Finset ℕ)) : ℕ := ∑ T ∈ P31.powerset, (mobC (ind F) T).natAbs

theorem cntF_eq (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (F : Finset (Finset ℕ)) :
    (cntF n P F : ℚ) =
      ∑ T ∈ P31.powerset, (mobC (ind F) T : ℚ) * (cntDvd n P (∏ p ∈ T, p) : ℚ) := by
  unfold cntF cntDvd
  rw [card_filter_eq_sum]
  simp_rw [card_filter_eq_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hP : P x
  · simp only [hP, true_and]
    have key : ∀ T ∈ P31.powerset, (mobC (ind F) T : ℚ) * (if (∏ p ∈ T, p) ∣ x then 1 else 0) =
        if T ∈ (sig x).powerset then (mobC (ind F) T : ℚ) else 0 := by
      intro T hT
      rw [mem_powerset] at hT
      have hiff := subset_sig_iff hT x
      by_cases h : (∏ p ∈ T, p) ∣ x
      · have h' : T ∈ (sig x).powerset := mem_powerset.2 (hiff.2 h)
        simp [h, h']
      · have h' : T ∉ (sig x).powerset := fun h' => h (hiff.1 (mem_powerset.1 h'))
        simp [h, h']
    rw [sum_congr rfl key, ← sum_filter]
    have hfil : P31.powerset.filter (· ∈ (sig x).powerset) = (sig x).powerset := by
      ext T; simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (sig_subset x), h⟩⟩
    rw [hfil]
    have := sum_mobC (ind F) (sig x)
    have h2 : ((∑ T ∈ (sig x).powerset, mobC (ind F) T : ℤ) : ℚ) = (ind F (sig x) : ℚ) := by
      rw [this]
    push_cast at h2
    rw [h2]
    unfold ind; split_ifs <;> simp
  · simp [hP]

theorem mass_eq_sum (F : Finset (Finset ℕ)) (M : ℚ) :
    M * mass F = ∑ T ∈ P31.powerset, (mobC (ind F) T : ℚ) * (M / ((∏ p ∈ T, p : ℕ) : ℚ)) := by
  have h := sum_mobC_mul (ind F) (fun p => 1 / (p:ℚ)) P31
  unfold mass dens
  have e : ∀ T ∈ P31.powerset, (mobC (ind F) T : ℚ) * (M / ((∏ p ∈ T, p : ℕ) : ℚ)) =
      M * ((mobC (ind F) T : ℚ) * ∏ p ∈ T, (1 / (p:ℚ))) := by
    intro T _
    push_cast
    rw [prod_div_distrib, prod_const_one]
    ring
  rw [sum_congr rfl e, ← mul_sum, h]

/-- **CRT error bound for an arbitrary family.** -/
theorem cntF_err (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (F : Finset (Finset ℕ)) (M B : ℚ)
    (h : ∀ T ⊆ P31, |(cntDvd n P (∏ p ∈ T, p) : ℚ) - M / ((∏ p ∈ T, p : ℕ) : ℚ)| ≤ B) :
    |(cntF n P F : ℚ) - M * mass F| ≤ B * (L1 F : ℚ) := by
  rw [cntF_eq, mass_eq_sum, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  unfold L1
  rw [Nat.cast_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => ?_)
  rw [abs_mul, mul_comm B]
  have hc : |(mobC (ind F) T : ℚ)| = ((mobC (ind F) T).natAbs : ℚ) := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  rw [hc]
  exact mul_le_mul_of_nonneg_left (h T (mem_powerset.1 hT)) (by positivity)

lemma prod_cop6 {T : Finset ℕ} (hT : T ⊆ P31) : Nat.Coprime (∏ p ∈ T, p) 6 :=
  Nat.Coprime.prod_left (fun p hp => prime_ge5_cop6 (P31_prime p (hT hp)) (P31_ge5 p (hT hp)))

lemma prod_pos31 {T : Finset ℕ} (hT : T ⊆ P31) : 0 < ∏ p ∈ T, p :=
  prod_pos (fun p hp => (P31_prime p (hT hp)).pos)

/-- Units: `|#{x ≤ n, x ≡ ±1 (6), sig x ∈ F} - (n/3) mass F| ≤ (2/3) L1 F`. -/
theorem crt_units (n : ℕ) (F : Finset (Finset ℕ)) :
    |(cntF n Uc F : ℚ) - (n / 3 : ℚ) * mass F| ≤ 2 / 3 * (L1 F : ℚ) := by
  apply cntF_err
  intro T hT
  have := err_uc n _ (prod_pos31 hT) _ (cntDvd_uc n _ (prod_cop6 hT))
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- `T`-class: `|#{x ≤ n, x ≡ 3 (6), sig x ∈ F} - (n/6) mass F| ≤ (1/2) L1 F`. -/
theorem crt_T (n : ℕ) (F : Finset (Finset ℕ)) :
    |(cntF n Tc F : ℚ) - (n / 6 : ℚ) * mass F| ≤ 1 / 2 * (L1 F : ℚ) := by
  apply cntF_err
  intro T hT
  have := err_tc n _ (prod_pos31 hT)
  rw [cntDvd_tc n _ (prod_cop6 hT)]
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-! ## 4. Lists indexed by subsets (for the kernel computation of the L1 constant) -/

/-- Values of `h` on all subsets of `ps`, in a fixed recursive order. -/
def tab {α : Type*} : List ℕ → (Finset ℕ → α) → List α
  | [], h => [h ∅]
  | p :: ps, h => tab ps h ++ tab ps (fun S => h (insert p S))

theorem tab_length {α : Type*} (ps : List ℕ) (h : Finset ℕ → α) :
    (tab ps h).length = 2 ^ ps.length := by
  induction ps generalizing h with
  | nil => simp [tab]
  | cons p ps ih => simp [tab, ih, pow_succ]; ring

theorem tab_map {α β : Type*} (ps : List ℕ) (h : Finset ℕ → α) (f : α → β) :
    (tab ps h).map f = tab ps (fun S => f (h S)) := by
  induction ps generalizing h with
  | nil => simp [tab]
  | cons p ps ih => simp [tab, ih]

theorem tab_zipWith {α β γ : Type*} (ps : List ℕ) (h1 : Finset ℕ → α) (h2 : Finset ℕ → β)
    (f : α → β → γ) :
    List.zipWith f (tab ps h1) (tab ps h2) = tab ps (fun S => f (h1 S) (h2 S)) := by
  induction ps generalizing h1 h2 with
  | nil => simp [tab]
  | cons p ps ih =>
    simp only [tab]
    rw [List.zipWith_append (by rw [tab_length, tab_length]), ih, ih]

theorem tab_congr {α : Type*} (ps : List ℕ) {h1 h2 : Finset ℕ → α}
    (h : ∀ S ⊆ ps.toFinset, h1 S = h2 S) : tab ps h1 = tab ps h2 := by
  induction ps generalizing h1 h2 with
  | nil => simp only [tab]; rw [h ∅ (empty_subset _)]
  | cons p ps ih =>
    simp only [tab]
    rw [ih (fun S hS => h S (hS.trans (by simp [List.toFinset_cons]))),
      ih (fun S hS => h (insert p S) (insert_subset (by simp) (hS.trans (by simp))))]

theorem mem_tab {α : Type*} (ps : List ℕ) (h : Finset ℕ → α) {S : Finset ℕ}
    (hS : S ⊆ ps.toFinset) : h S ∈ tab ps h := by
  induction ps generalizing h S with
  | nil =>
    simp only [List.toFinset_nil, subset_empty] at hS
    subst hS; simp [tab]
  | cons p ps ih =>
    simp only [tab, List.mem_append]
    by_cases hp : p ∈ S
    · right
      have h' : S.erase p ⊆ ps.toFinset := by
        intro x hx
        have hx' := hS (mem_of_mem_erase hx)
        simp only [List.toFinset_cons, mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact absurd hx (notMem_erase x S)
        · exact hx'
      have := ih (fun T => h (insert p T)) h'
      rwa [insert_erase hp] at this
    · left
      apply ih h
      intro x hx
      have hx' := hS hx
      simp only [List.toFinset_cons, mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact absurd hx hp
      · exact hx'

theorem tab_sum {β : Type*} [AddCommMonoid β] (ps : List ℕ) (hnd : ps.Nodup) (h : Finset ℕ → β) :
    (tab ps h).sum = ∑ T ∈ ps.toFinset.powerset, h T := by
  induction ps generalizing h with
  | nil => simp [tab]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp : p ∉ ps.toFinset := by simpa using hnd.1
    simp only [tab, List.sum_append, List.toFinset_cons]
    rw [sum_powerset_insert hp, ih hnd.2, ih hnd.2]

/-- Fast Möbius transform on a list of length `2^|ps|`. -/
def mob : List ℕ → List ℤ → List ℤ
  | [], l => l
  | _ :: ps, l =>
    let a := mob ps (l.take (2 ^ ps.length))
    a ++ List.zipWith (· - ·) (mob ps (l.drop (2 ^ ps.length))) a

theorem mob_tab (ps : List ℕ) (hnd : ps.Nodup) (g : Finset ℕ → ℤ) :
    mob ps (tab ps g) = tab ps (mobC g) := by
  induction ps generalizing g with
  | nil => simp [mob, tab, mobC]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp : p ∉ ps.toFinset := by simpa using hnd.1
    simp only [mob, tab]
    have hl := tab_length ps g
    rw [List.take_left' hl, List.drop_left' hl, ih hnd.2, ih hnd.2, tab_zipWith]
    congr 1
    apply tab_congr
    intro S hS
    rw [mobC_insert g (fun h => hp (hS h))]

/-! ## 5. Integer keys for `ρ` of subsets -/

/-- `key(S) = ∏_{p∈S} (p-1) · ∏_{p ∈ ps∖S} p`, so `ρ(S) = key(S)/∏ps`. -/
def keyF (ps : List ℕ) (S : Finset ℕ) : ℕ := (∏ p ∈ S, (p - 1)) * ∏ p ∈ ps.toFinset \ S, p

/-- The keys of all subsets, computed recursively. -/
def keyL : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => (keyL ps).map (· * p) ++ (keyL ps).map (· * (p - 1))

theorem keyL_eq (ps : List ℕ) (hnd : ps.Nodup) : keyL ps = tab ps (keyF ps) := by
  induction ps with
  | nil => simp [keyL, tab, keyF]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp : p ∉ ps.toFinset := by simpa using hnd.1
    simp only [keyL, tab, ih hnd.2, tab_map]
    congr 1
    · apply tab_congr
      intro S hS
      have hpS : p ∉ S := fun h => hp (hS h)
      simp only [keyF, List.toFinset_cons]
      rw [insert_sdiff_of_notMem _ hpS, prod_insert (fun h => hp (mem_sdiff.1 h).1)]
      ring
    · apply tab_congr
      intro S hS
      have hpS : p ∉ S := fun h => hp (hS h)
      simp only [keyF, List.toFinset_cons]
      have hsd : insert p ps.toFinset \ insert p S = ps.toFinset \ S := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, fun h => h.elim (fun h' => hp (h' ▸ h1)) h2⟩
      rw [hsd, prod_insert hpS]
      ring

theorem rhoS_mul_prod (ps : List ℕ) {S : Finset ℕ} (hS : S ⊆ ps.toFinset)
    (hpos : ∀ p ∈ ps.toFinset, 1 ≤ p) :
    rhoS S * (∏ p ∈ ps.toFinset, (p : ℚ)) = (keyF ps S : ℚ) := by
  unfold rhoS keyF
  rw [← prod_sdiff hS]
  push_cast
  have : (∏ p ∈ S, (1 - 1 / (p:ℚ))) * ∏ p ∈ S, (p:ℚ) = ∏ p ∈ S, ((p - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have h1 := hpos p (hS hp)
    have hp0 : (p:ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub h1]; field_simp; push_cast; ring
  rw [← this]; ring

/-! ## 6. Threshold families and the L1 constant `799` -/

/-- The threshold family `{S ⊆ P31 : ρ(S) ≤ t}` (up-closed). -/
def thrFam (t : ℚ) : Finset (Finset ℕ) := P31.powerset.filter (fun S => rhoS S ≤ t)

/-- The list-computed L1 norm for the integer key threshold `θ`. -/
def L1L (θ : ℕ) : ℕ :=
  ((mob ps31 ((keyL ps31).map (fun k => if k ≤ θ then (1:ℤ) else 0))).map Int.natAbs).sum

/-- Checker: every key threshold in the list has L1 norm `≤ 799`. -/
def crtChk (l : List ℕ) : Bool := l.all (fun θ => decide (L1L θ ≤ 799))

set_option maxRecDepth 100000 in
theorem crtChk0 : crtChk (((keyL ps31).drop 0).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk1 : crtChk (((keyL ps31).drop 8).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk2 : crtChk (((keyL ps31).drop 16).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk3 : crtChk (((keyL ps31).drop 24).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk4 : crtChk (((keyL ps31).drop 32).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk5 : crtChk (((keyL ps31).drop 40).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk6 : crtChk (((keyL ps31).drop 48).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk7 : crtChk (((keyL ps31).drop 56).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk8 : crtChk (((keyL ps31).drop 64).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk9 : crtChk (((keyL ps31).drop 72).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk10 : crtChk (((keyL ps31).drop 80).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk11 : crtChk (((keyL ps31).drop 88).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk12 : crtChk (((keyL ps31).drop 96).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk13 : crtChk (((keyL ps31).drop 104).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk14 : crtChk (((keyL ps31).drop 112).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk15 : crtChk (((keyL ps31).drop 120).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk16 : crtChk (((keyL ps31).drop 128).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk17 : crtChk (((keyL ps31).drop 136).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk18 : crtChk (((keyL ps31).drop 144).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk19 : crtChk (((keyL ps31).drop 152).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk20 : crtChk (((keyL ps31).drop 160).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk21 : crtChk (((keyL ps31).drop 168).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk22 : crtChk (((keyL ps31).drop 176).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk23 : crtChk (((keyL ps31).drop 184).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk24 : crtChk (((keyL ps31).drop 192).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk25 : crtChk (((keyL ps31).drop 200).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk26 : crtChk (((keyL ps31).drop 208).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk27 : crtChk (((keyL ps31).drop 216).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk28 : crtChk (((keyL ps31).drop 224).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk29 : crtChk (((keyL ps31).drop 232).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk30 : crtChk (((keyL ps31).drop 240).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk31 : crtChk (((keyL ps31).drop 248).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk32 : crtChk (((keyL ps31).drop 256).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk33 : crtChk (((keyL ps31).drop 264).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk34 : crtChk (((keyL ps31).drop 272).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk35 : crtChk (((keyL ps31).drop 280).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk36 : crtChk (((keyL ps31).drop 288).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk37 : crtChk (((keyL ps31).drop 296).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk38 : crtChk (((keyL ps31).drop 304).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk39 : crtChk (((keyL ps31).drop 312).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk40 : crtChk (((keyL ps31).drop 320).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk41 : crtChk (((keyL ps31).drop 328).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk42 : crtChk (((keyL ps31).drop 336).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk43 : crtChk (((keyL ps31).drop 344).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk44 : crtChk (((keyL ps31).drop 352).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk45 : crtChk (((keyL ps31).drop 360).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk46 : crtChk (((keyL ps31).drop 368).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk47 : crtChk (((keyL ps31).drop 376).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk48 : crtChk (((keyL ps31).drop 384).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk49 : crtChk (((keyL ps31).drop 392).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk50 : crtChk (((keyL ps31).drop 400).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk51 : crtChk (((keyL ps31).drop 408).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk52 : crtChk (((keyL ps31).drop 416).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk53 : crtChk (((keyL ps31).drop 424).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk54 : crtChk (((keyL ps31).drop 432).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk55 : crtChk (((keyL ps31).drop 440).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk56 : crtChk (((keyL ps31).drop 448).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk57 : crtChk (((keyL ps31).drop 456).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk58 : crtChk (((keyL ps31).drop 464).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk59 : crtChk (((keyL ps31).drop 472).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk60 : crtChk (((keyL ps31).drop 480).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk61 : crtChk (((keyL ps31).drop 488).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk62 : crtChk (((keyL ps31).drop 496).take 8) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem crtChk63 : crtChk (((keyL ps31).drop 504).take 8) = true := by
  decide +kernel

theorem keyL_length : (keyL ps31).length = 512 := by
  rw [keyL_eq ps31 ps31_nodup, tab_length]; rfl

theorem all_of_chunks {α : Type*} (f : α → Bool) (k : ℕ) :
    ∀ (N : ℕ) (l : List α), l.length ≤ k * N →
      (∀ i < N, ((l.drop (k * i)).take k).all f = true) → l.all f = true := by
  intro N
  induction N with
  | zero =>
    intro l hl _
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [this]
  | succ N ih =>
    intro l hl h
    rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih _ (by simp; rw [Nat.mul_succ] at hl; omega) ?_⟩
    intro i hi
    have := h (i + 1) (by omega)
    rw [List.drop_drop, show k + k * i = k * (i + 1) by ring]; exact this

theorem crtChk_all : crtChk (keyL ps31) = true := by
  unfold crtChk
  apply all_of_chunks _ 8 64 _ (by rw [keyL_length])
  intro i hi
  interval_cases i
  · exact crtChk0
  · exact crtChk1
  · exact crtChk2
  · exact crtChk3
  · exact crtChk4
  · exact crtChk5
  · exact crtChk6
  · exact crtChk7
  · exact crtChk8
  · exact crtChk9
  · exact crtChk10
  · exact crtChk11
  · exact crtChk12
  · exact crtChk13
  · exact crtChk14
  · exact crtChk15
  · exact crtChk16
  · exact crtChk17
  · exact crtChk18
  · exact crtChk19
  · exact crtChk20
  · exact crtChk21
  · exact crtChk22
  · exact crtChk23
  · exact crtChk24
  · exact crtChk25
  · exact crtChk26
  · exact crtChk27
  · exact crtChk28
  · exact crtChk29
  · exact crtChk30
  · exact crtChk31
  · exact crtChk32
  · exact crtChk33
  · exact crtChk34
  · exact crtChk35
  · exact crtChk36
  · exact crtChk37
  · exact crtChk38
  · exact crtChk39
  · exact crtChk40
  · exact crtChk41
  · exact crtChk42
  · exact crtChk43
  · exact crtChk44
  · exact crtChk45
  · exact crtChk46
  · exact crtChk47
  · exact crtChk48
  · exact crtChk49
  · exact crtChk50
  · exact crtChk51
  · exact crtChk52
  · exact crtChk53
  · exact crtChk54
  · exact crtChk55
  · exact crtChk56
  · exact crtChk57
  · exact crtChk58
  · exact crtChk59
  · exact crtChk60
  · exact crtChk61
  · exact crtChk62
  · exact crtChk63

theorem L1L_le {θ : ℕ} (hθ : θ ∈ keyL ps31) : L1L θ ≤ 799 := by
  have := crtChk_all
  unfold crtChk at this
  rw [List.all_eq_true] at this
  simpa using this θ hθ

theorem L1_eq_L1L (g : Finset ℕ → ℤ) (θ : ℕ)
    (hg : ∀ S ⊆ P31, g S = if keyF ps31 S ≤ θ then 1 else 0) :
    (∑ T ∈ P31.powerset, (mobC g T).natAbs) = L1L θ := by
  unfold L1L
  rw [keyL_eq ps31 ps31_nodup, tab_map, mob_tab ps31 ps31_nodup, tab_map,
    tab_sum ps31 ps31_nodup]
  apply sum_congr rfl
  intro T hT
  congr 1
  apply mobC_congr
  intro S hS
  exact hg S ((hS.trans (mem_powerset.1 hT)))

lemma ps31_pos : ∀ p ∈ ps31.toFinset, 1 ≤ p := fun p hp => (P31_prime p hp).one_lt.le

/-- **The L1 constant (kernel-checked): `∑_{T ⊆ P31} |c_T| ≤ 799` for every threshold family.** -/
theorem L1_thrFam_le (t : ℚ) : L1 (thrFam t) ≤ 799 := by
  by_cases hne : (thrFam t).Nonempty
  · obtain ⟨S0, hS0, hmax⟩ := exists_max_image (thrFam t) (keyF ps31) hne
    have hS0' := mem_filter.1 hS0
    have hS0P : S0 ⊆ P31 := mem_powerset.1 hS0'.1
    have hpp : (0:ℚ) < ∏ p ∈ ps31.toFinset, (p : ℚ) :=
      prod_pos (fun p hp => by have := ps31_pos p hp; positivity)
    unfold L1
    rw [L1_eq_L1L _ (keyF ps31 S0)]
    · apply L1L_le
      rw [keyL_eq ps31 ps31_nodup]
      exact mem_tab _ _ hS0P
    · intro S hS
      unfold ind thrFam
      simp only [mem_filter, mem_powerset, hS, true_and]
      by_cases h : rhoS S ≤ t
      · rw [if_pos h, if_pos (hmax S (mem_filter.2 ⟨mem_powerset.2 hS, h⟩))]
      · rw [if_neg h, if_neg]
        intro hk
        apply h
        have e1 := rhoS_mul_prod ps31 hS ps31_pos
        have e2 := rhoS_mul_prod ps31 hS0P ps31_pos
        have hk' : (keyF ps31 S : ℚ) ≤ keyF ps31 S0 := by exact_mod_cast hk
        have : rhoS S ≤ rhoS S0 := by
          rw [← e1, ← e2] at hk'
          exact le_of_mul_le_mul_right hk' hpp
        exact this.trans hS0'.2
  · rw [not_nonempty_iff_eq_empty] at hne
    unfold L1
    rw [hne]
    have : ∀ T ∈ P31.powerset, (mobC (ind ∅) T).natAbs = 0 := by
      intro T _
      simp [mobC, ind]
    rw [sum_congr rfl this]; simp

/-- **Ingredient (i), units.** For every `n` and every threshold `t`,
`|#{x ≤ n : x ≡ ±1 (6), ρ31(sig x) ≤ t} - (n/3)·mass(thrFam t)| ≤ 533`. -/
theorem crt_units_thr (n : ℕ) (t : ℚ) :
    |(cntF n Uc (thrFam t) : ℚ) - (n / 3 : ℚ) * mass (thrFam t)| ≤ 533 := by
  have h1 := crt_units n (thrFam t)
  have h2 : (L1 (thrFam t) : ℚ) ≤ 799 := by exact_mod_cast L1_thrFam_le t
  linarith

/-- **Ingredient (i), `T`-class.** `|#{x ≤ n : x ≡ 3 (6), ρ31(sig x) ≤ t} - (n/6)·mass| ≤ 400`
(the manuscript uses the weaker `799`). -/
theorem crt_T_thr (n : ℕ) (t : ℚ) :
    |(cntF n Tc (thrFam t) : ℚ) - (n / 6 : ℚ) * mass (thrFam t)| ≤ 400 := by
  have h1 := crt_T n (thrFam t)
  have h2 : (L1 (thrFam t) : ℚ) ≤ 799 := by exact_mod_cast L1_thrFam_le t
  linarith

end Erdos883.Asym
