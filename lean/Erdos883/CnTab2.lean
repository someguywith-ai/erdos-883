import Erdos883.CnCheck2
import Mathlib.Data.Nat.Prime.Basic

/-!
# C(n), agent L8: table checks by the union bound over prime factors

L6's tables need, for every unit `x` at rank `a`, upper bounds `hc C x ≤ T a` for the classes
`C` = evens, `T`-elements, `E`-elements, other units (and for `T`-elements `x`, `C` = `E`).
Instead of counting `gcd`s over `C` (cost `≈ n` per `x`), the certificate gives the list `P` of
prime factors of `x` (each checked prime by trial division, and `x` checked to have no other prime
factor); then `hc C x ≤ Σ_{p ∈ P} #{y ∈ C : p ∣ y}`, and these counts have closed forms
(`p` coprime to 6):
* evens: `n/(2p)`;  `T`: `n/(3p) - n/(6p)`;  `E`: `n/(2p) - n/(6p)`;
* units: `n/p - n/(2p) - n/(3p) + n/(6p)` (minus 1 for `x` itself in `ncU`).

The results are exactly the hypotheses `h1 … h5` of `statement_of_parts2`, so the rest of L6's
pipeline is unchanged. (The tables themselves must be generated with these weaker bounds.)
-/

namespace Erdos883
namespace Cn

open Finset

/-! ## Primality by trial division -/

def trialB (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => cond (Nat.blt p (Nat.mul d d)) true
      (and (not (Nat.beq (Nat.mod p d) 0)) (trialB p f (Nat.succ d)))

theorem trialB_sound (p : ℕ) : ∀ f d, trialB p f d = true →
    ∃ e, d ≤ e ∧ p < e * e ∧ ∀ m, d ≤ m → m < e → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [trialB] at h
  | succ f ih =>
    intro d h
    simp only [trialB, pblt, pbeq, pmul, pmod, Bool.cond_eq_ite, decide_eq_true_eq] at h
    split_ifs at h with h1
    · exact ⟨d, le_rfl, h1, fun m h2 h3 => absurd h3 (by omega)⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨e, he1, he2, he3⟩ := ih _ h.2
      refine ⟨e, by omega, he2, fun m hm1 hm2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hm1
      · intro hd; exact h.1 (Nat.mod_eq_zero_of_dvd hd)
      · exact he3 m (by omega) hm2

def primeB (p : ℕ) : Bool := and (Nat.ble 2 p) (trialB p 64 2)

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, pble, decide_eq_true_eq] at h
  obtain ⟨e, -, he2, he3⟩ := trialB_sound p 64 2 h.2
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm1 hm2 => he3 m hm1 ?_⟩
  have := Nat.le_sqrt.1 hm2
  by_contra hc
  push Not at hc
  have := Nat.mul_le_mul hc hc
  omega

/-! ## No other prime factors -/

def divOut (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => cond (and (Nat.blt 1 p) (and (Nat.blt 0 x) (Nat.beq (Nat.mod x p) 0)))
      (divOut p f (Nat.div x p)) x

theorem dvd_divOut {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    ∀ f x, q ∣ x → q ∣ divOut p f x := by
  intro f
  induction f with
  | zero => intro x h; exact h
  | succ f ih =>
    intro x h
    simp only [divOut, pblt, pbeq, pmod, pdiv, Bool.cond_eq_ite, Bool.and_eq_true,
      decide_eq_true_eq]
    split_ifs with hc
    · apply ih
      obtain ⟨-, -, h3⟩ := hc
      have hx : x = p * (x / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)).symm
      rw [hx] at h
      rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1 h') hne
      · exact h'
    · exact h

def strip : ℕ → List ℕ → ℕ
  | x, [] => x
  | x, p :: P => strip (divOut p 16 x) P

theorem mem_of_strip {q : ℕ} (hq : q.Prime) : ∀ (P : List ℕ) (x : ℕ), (∀ p ∈ P, p.Prime) →
    strip x P = 1 → q ∣ x → q ∈ P := by
  intro P
  induction P with
  | nil => intro x _ h hd; simp only [strip] at h; subst h; exact absurd (Nat.le_of_dvd one_pos hd) (by have := hq.two_le; omega)
  | cons p P ih =>
    intro x hP h hd
    by_cases hqp : q = p
    · subst hqp; simp
    · have := ih (divOut p 16 x) (fun r hr => hP r (by simp [hr])) h
        (dvd_divOut (hP p (by simp)) hq hqp 16 x hd)
      simp [this]

/-! ## The union bound -/

theorem hc_le_sum (C : Finset ℕ) (x : ℕ) (P : List ℕ)
    (hP : ∀ q, q.Prime → q ∣ x → ∀ y ∈ C, q ∣ y → q ∈ P) :
    hc C x ≤ (P.map fun p => (C.filter (p ∣ ·)).card).sum := by
  have hsub : C.filter (fun y => ¬ Nat.Coprime x y) ⊆ C.filter (fun y => ∃ p ∈ P, p ∣ y) := by
    intro y hy
    rw [mem_filter] at hy ⊢
    obtain ⟨q, hq, hqx, hqy⟩ := Nat.Prime.not_coprime_iff_dvd.1 hy.2
    exact ⟨hy.1, q, hP q hq hqx y hy.1 hqy, hqy⟩
  refine (card_le_card hsub).trans ?_
  clear hP hsub
  induction P with
  | nil => simp
  | cons p P ih =>
    have : C.filter (fun y => ∃ r ∈ p :: P, r ∣ y) ⊆
        C.filter (p ∣ ·) ∪ C.filter (fun y => ∃ r ∈ P, r ∣ y) := by
      intro y hy
      simp only [mem_filter, List.mem_cons, mem_union] at hy ⊢
      obtain ⟨h1, r, hr, h2⟩ := hy
      rcases hr with rfl | hr
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, r, hr, h2⟩
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## Closed-form counts (for `p` coprime to 6) -/

def mult (n a : ℕ) : Finset ℕ := (Icc 1 n).filter (a ∣ ·)

theorem card_mult (n a : ℕ) : (mult n a).card = n / a := by
  unfold mult
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext y; simp; omega, filter_insert]
    by_cases h : a ∣ n + 1
    · rw [if_pos h, card_insert_of_notMem (by simp), ih, Nat.succ_div_of_dvd h]
    · rw [if_neg h, ih, Nat.succ_div_of_not_dvd h]

theorem mult_sub {n a b : ℕ} (h : a ∣ b) : mult n b ⊆ mult n a := by
  intro y hy; simp only [mult, mem_filter] at hy ⊢; exact ⟨hy.1, h.trans hy.2⟩

theorem dvd_mul_of_cop {a b y : ℕ} (hab : Nat.Coprime a b) (ha : a ∣ y) (hb : b ∣ y) : a * b ∣ y :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha hb

theorem cop2 {p : ℕ} (h2 : p % 2 = 1) : Nat.Coprime 2 p := by
  rw [Nat.Coprime, Nat.gcd_rec, h2]; rfl
theorem cop3 {p : ℕ} (h3 : p % 3 ≠ 0) : Nat.Coprime 3 p := by
  rw [Nat.Coprime, Nat.gcd_rec]
  have : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

theorem cnt_evs {n p : ℕ} (h2 : p % 2 = 1) : ((evs n).filter (p ∣ ·)).card = n / (2 * p) := by
  rw [← card_mult]
  congr 1
  ext y
  simp only [evs, mult, mem_filter]
  constructor
  · rintro ⟨⟨h1, h2'⟩, h3⟩; exact ⟨h1, dvd_mul_of_cop (cop2 h2) (Nat.dvd_of_mod_eq_zero h2') h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl).trans h3)⟩, (Dvd.intro_left _ rfl).trans h3⟩

theorem cnt_tts {n p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    ((tts n).filter (p ∣ ·)).card = n / (3 * p) - n / (6 * p) := by
  rw [← card_mult, ← card_mult, ← card_sdiff_of_subset (mult_sub (a := 3 * p) (b := 6 * p)
    ⟨2, by omega⟩)]
  congr 1
  ext y
  simp only [tts, mult, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h4⟩, h5⟩
    refine ⟨⟨h1, dvd_mul_of_cop (cop3 h3) (Nat.dvd_of_mod_eq_zero (by omega)) h5⟩, ?_⟩
    rintro ⟨-, h6⟩
    have := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl : 6 ∣ 6 * p).trans h6)
    omega
  · rintro ⟨⟨h1, h4⟩, h5⟩
    refine ⟨⟨h1, ?_⟩, (Dvd.intro_left _ rfl).trans h4⟩
    have h3y : y % 3 = 0 := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl).trans h4)
    by_cases h2y : y % 2 = 0
    · exact absurd ⟨h1, show 6 * p ∣ y from by
        have := dvd_mul_of_cop (show Nat.Coprime 2 (3 * p) from
          Nat.Coprime.mul_right (by decide) (cop2 h2)) (Nat.dvd_of_mod_eq_zero h2y) h4
        rwa [← mul_assoc] at this⟩ h5
    · omega

theorem cnt_ens {n p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    ((ens n).filter (p ∣ ·)).card = n / (2 * p) - n / (6 * p) := by
  rw [← card_mult, ← card_mult, ← card_sdiff_of_subset (mult_sub (a := 2 * p) (b := 6 * p)
    ⟨3, by omega⟩)]
  congr 1
  ext y
  simp only [ens, mult, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h4⟩, h5⟩
    refine ⟨⟨h1, dvd_mul_of_cop (cop2 h2) (Nat.dvd_of_mod_eq_zero (by omega)) h5⟩, ?_⟩
    rintro ⟨-, h6⟩
    have := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl : 6 ∣ 6 * p).trans h6)
    omega
  · rintro ⟨⟨h1, h4⟩, h5⟩
    refine ⟨⟨h1, ?_⟩, (Dvd.intro_left _ rfl).trans h4⟩
    have h2y : y % 2 = 0 := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl).trans h4)
    by_cases h3y : y % 3 = 0
    · exact absurd ⟨h1, show 6 * p ∣ y from by
        have := dvd_mul_of_cop (show Nat.Coprime 3 (2 * p) from
          Nat.Coprime.mul_right (by decide) (cop3 h3)) (Nat.dvd_of_mod_eq_zero h3y) h4
        rwa [← mul_assoc] at this⟩ h5
    · omega

theorem cnt_uns_le {n p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    ((uns n).filter (p ∣ ·)).card ≤ n / p - n / (2 * p) - n / (3 * p) + n / (6 * p) := by
  have hsub : (uns n).filter (p ∣ ·) ⊆ mult n p \ (mult n (2 * p) ∪ mult n (3 * p)) := by
    intro y hy
    simp only [uns, mult, mem_filter, mem_sdiff, mem_union] at hy ⊢
    obtain ⟨⟨h1, h4⟩, h5⟩ := hy
    refine ⟨⟨h1, h5⟩, ?_⟩
    rintro (⟨-, h6⟩ | ⟨-, h6⟩)
    · have := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl : 2 ∣ 2 * p).trans h6); omega
    · have := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl : 3 ∣ 3 * p).trans h6); omega
  have hU : mult n (2 * p) ∪ mult n (3 * p) ⊆ mult n p := by
    intro y hy; rw [mem_union] at hy
    rcases hy with hy | hy
    · exact mult_sub (Dvd.intro_left _ rfl) hy
    · exact mult_sub (Dvd.intro_left _ rfl) hy
  have hI : mult n (2 * p) ∩ mult n (3 * p) = mult n (6 * p) := by
    ext y
    simp only [mult, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨h1, h4⟩, -, h5⟩
      have := dvd_mul_of_cop (show Nat.Coprime 3 (2 * p) from
        Nat.Coprime.mul_right (by decide) (cop3 h3)) ((Dvd.intro _ rfl).trans h5) h4
      exact ⟨h1, by rwa [← mul_assoc] at this⟩
    · rintro ⟨h1, h4⟩
      exact ⟨⟨h1, (show 2 * p ∣ 6 * p from ⟨3, by omega⟩).trans h4⟩,
        ⟨h1, (show 3 * p ∣ 6 * p from ⟨2, by omega⟩).trans h4⟩⟩
  have e1 := card_union_add_card_inter (mult n (2 * p)) (mult n (3 * p))
  rw [hI, card_mult, card_mult, card_mult] at e1
  have e2 := card_sdiff_of_subset hU
  rw [card_mult] at e2
  have := card_le_card hsub
  have h4 := card_le_card hU
  rw [card_mult] at h4
  generalize n / (2 * p) = B at *
  generalize n / (3 * p) = C3 at *
  generalize n / (6 * p) = D at *
  generalize n / p = A at *
  generalize #(mult n (2 * p) ∪ mult n (3 * p)) = X at *
  omega

/-! ## Factor certificates and bounds -/

/-- `P` lists prime factors of the unit `x`, all coprime to 6, dividing `x`, and nothing else
divides `x`. -/
def facU (x : ℕ) (P : List ℕ) : Bool :=
  and (Nat.beq (strip x P) 1)
    (P.all fun p => and (primeB p) (and (Nat.beq (Nat.mod x p) 0)
      (and (Nat.beq (Nat.mod p 2) 1) (not (Nat.beq (Nat.mod p 3) 0)))))

/-- For a `T`-element `x`: its prime factors are `3` and those in `P` (coprime to 6). -/
def facT (x : ℕ) (P : List ℕ) : Bool :=
  and (Nat.beq (strip x (3 :: P)) 1)
    (P.all fun p => and (primeB p) (and (Nat.beq (Nat.mod p 2) 1) (not (Nat.beq (Nat.mod p 3) 0))))

def bEv (n : ℕ) (P : List ℕ) : ℕ := (P.map fun p => n / (2 * p)).sum
def bT (n : ℕ) (P : List ℕ) : ℕ := (P.map fun p => n / (3 * p) - n / (6 * p)).sum
def bE (n : ℕ) (P : List ℕ) : ℕ := (P.map fun p => n / (2 * p) - n / (6 * p)).sum
def bU (n : ℕ) (P : List ℕ) : ℕ :=
  (P.map fun p => n / p - n / (2 * p) - n / (3 * p) + n / (6 * p) - 1).sum

theorem facU_spec {x : ℕ} {P : List ℕ} (h : facU x P = true) :
    (∀ q, q.Prime → q ∣ x → q ∈ P) ∧
      ∀ p ∈ P, p.Prime ∧ p ∣ x ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := by
  simp only [facU, Bool.and_eq_true, pbeq, pmod, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  have hP : ∀ p ∈ P, p.Prime ∧ p ∣ x ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := fun p hp =>
    ⟨primeB_sound (h.2 p hp).1, Nat.dvd_of_mod_eq_zero (h.2 p hp).2.1, (h.2 p hp).2.2.1,
      (h.2 p hp).2.2.2⟩
  exact ⟨fun q hq hd => mem_of_strip hq P x (fun p hp => (hP p hp).1) h.1 hd, hP⟩

theorem facT_spec {x : ℕ} {P : List ℕ} (h : facT x P = true) :
    (∀ q, q.Prime → q ∣ x → q = 3 ∨ q ∈ P) ∧ ∀ p ∈ P, p.Prime ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := by
  simp only [facT, Bool.and_eq_true, pbeq, pmod, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  have hP : ∀ p ∈ P, p.Prime ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := fun p hp =>
    ⟨primeB_sound (h.2 p hp).1, (h.2 p hp).2.1, (h.2 p hp).2.2⟩
  refine ⟨fun q hq hd => ?_, hP⟩
  have := mem_of_strip hq (3 :: P) x (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Nat.prime_three
    · exact (hP p hp).1) h.1 hd
  simpa using this

theorem sum_le_map {P : List ℕ} {f g : ℕ → ℕ} (h : ∀ p ∈ P, f p ≤ g p) :
    (P.map f).sum ≤ (P.map g).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem hcEv_le {n x : ℕ} {P : List ℕ} (h : facU x P = true) : hc (evs n) x ≤ bEv n P := by
  obtain ⟨h1, h2⟩ := facU_spec h
  refine (hc_le_sum _ x P fun q hq hd _ _ _ => h1 q hq hd).trans (le_of_eq ?_)
  unfold bEv; congr 1; apply List.map_congr_left; intro p hp; exact cnt_evs (h2 p hp).2.2.1

theorem hcT_le {n x : ℕ} {P : List ℕ} (h : facU x P = true) : hc (tts n) x ≤ bT n P := by
  obtain ⟨h1, h2⟩ := facU_spec h
  refine (hc_le_sum _ x P fun q hq hd _ _ _ => h1 q hq hd).trans (le_of_eq ?_)
  unfold bT; congr 1; apply List.map_congr_left; intro p hp
  exact cnt_tts (h2 p hp).2.2.1 (h2 p hp).2.2.2

theorem hcE_le {n x : ℕ} {P : List ℕ} (h : facU x P = true) : hc (ens n) x ≤ bE n P := by
  obtain ⟨h1, h2⟩ := facU_spec h
  refine (hc_le_sum _ x P fun q hq hd _ _ _ => h1 q hq hd).trans (le_of_eq ?_)
  unfold bE; congr 1; apply List.map_congr_left; intro p hp
  exact cnt_ens (h2 p hp).2.2.1 (h2 p hp).2.2.2

theorem ncU_le {n x : ℕ} {P : List ℕ} (hx : x ∈ uns n) (h : facU x P = true) : ncU n x ≤ bU n P := by
  obtain ⟨h1, h2⟩ := facU_spec h
  unfold ncU
  refine (hc_le_sum _ x P fun q hq hd _ _ _ => h1 q hq hd).trans ?_
  unfold bU
  apply sum_le_map
  intro p hp
  obtain ⟨-, hpx, hp2, hp3⟩ := h2 p hp
  have e : ((uns n).erase x).filter (p ∣ ·) = ((uns n).filter (p ∣ ·)).erase x := by
    ext y; simp only [mem_filter, mem_erase]; tauto
  rw [e, card_erase_of_mem (mem_filter.2 ⟨hx, hpx⟩)]
  exact Nat.sub_le_sub_right (cnt_uns_le hp2 hp3) 1

theorem hcET_le {n x : ℕ} {P : List ℕ} (h : facT x P = true) : hc (ens n) x ≤ bE n P := by
  obtain ⟨h1, h2⟩ := facT_spec h
  refine (hc_le_sum _ x P fun q hq hd y hy hqy => ?_).trans (le_of_eq ?_)
  · rcases h1 q hq hd with rfl | h
    · exfalso
      simp only [ens, mem_filter] at hy
      have := Nat.mod_eq_zero_of_dvd hqy
      omega
    · exact h
  · unfold bE; congr 1; apply List.map_congr_left; intro p hp
    exact cnt_ens (h2 p hp).2.1 (h2 p hp).2.2

/-! ## The table walks -/

def chkSufF (bnd : List ℕ → ℕ) (ok : ℕ → List ℕ → Bool) (T : ℕ) :
    List ℕ → List (List ℕ) → ℕ → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | x :: l, P :: F, i =>
    and (and (ok x P) (and (Nat.ble (bnd P) (tg T i)) (Nat.ble (tg T (Nat.succ i)) (tg T i))))
      (chkSufF bnd ok T l F (Nat.succ i))

theorem chkSufF_imp (h : ℕ → ℕ) (bnd : List ℕ → ℕ) (ok : ℕ → List ℕ → Bool) (T : ℕ) :
    ∀ (l : List ℕ) (F : List (List ℕ)) (i : ℕ),
      (∀ x ∈ l, ∀ P, ok x P = true → h x ≤ bnd P) →
      chkSufF bnd ok T l F i = true → checkSufB h (tget T) l i = true := by
  intro l
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons x l ih =>
    intro F i hle hc
    cases F with
    | nil => simp [chkSufF] at hc
    | cons P F =>
      simp only [chkSufF, checkSufB, Bool.and_eq_true, pble, decide_eq_true_eq, tg_eq,
        Nat.succ_eq_add_one] at hc ⊢
      exact ⟨⟨le_trans (hle x (by simp) P hc.1.1) hc.1.2.1, hc.1.2.2⟩,
        ih F _ (fun y hy => hle y (by simp [hy])) hc.2⟩

/-- Certificate extension: prime-factor lists aligned with `uL` and `tL`. -/
structure Fac where
  fu : List (List ℕ)
  ft : List (List ℕ)

theorem unit_of_mem {n : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true) {x : ℕ} (hx : x ∈ C.uL) :
    x ∈ uns n := ((valid_of_validB hv).2.2.1 x).1 hx

theorem h1_ofF {n : ℕ} {C : Cert} {F : Fac} (h : chkSufF (bEv n) facU C.ev C.uL F.fu 0 = true) :
    checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true :=
  chkSufF_imp _ _ _ _ _ _ _ (fun x _ P hP => by rw [← hc_evs_eq]; exact hcEv_le hP) h
theorem h2_ofF {n : ℕ} {C : Cert} {F : Fac} (h : chkSufF (bT n) facU C.tt C.uL F.fu 0 = true) :
    checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true :=
  chkSufF_imp _ _ _ _ _ _ _ (fun x _ P hP => by rw [← hc_tts_eq]; exact hcT_le hP) h
theorem h3_ofF {n : ℕ} {C : Cert} {F : Fac} (h : chkSufF (bE n) facU C.eu C.uL F.fu 0 = true) :
    checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true :=
  chkSufF_imp _ _ _ _ _ _ _ (fun x _ P hP => by rw [← hc_ens_eq]; exact hcE_le hP) h
theorem h4_ofF {n : ℕ} {C : Cert} {F : Fac} (hv : validB n C.uL C.tL = true)
    (h : chkSufF (bU n) facU C.nu C.uL F.fu 0 = true) :
    checkSufB (ncL n) (tget C.nu) C.uL 0 = true :=
  chkSufF_imp _ _ _ _ _ _ _ (fun x hx P hP => by
    rw [← ncU_eq_ncL]; exact ncU_le (unit_of_mem hv hx) hP) h
theorem h5_ofF {n : ℕ} {C : Cert} {F : Fac} (h : chkSufF (bE n) facT C.et C.tL F.ft 0 = true) :
    checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true :=
  chkSufF_imp _ _ _ _ _ _ _ (fun x _ P hP => by rw [← hc_ens_eq]; exact hcET_le hP) h

end Cn
end Erdos883
