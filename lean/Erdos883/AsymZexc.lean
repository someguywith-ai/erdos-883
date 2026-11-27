import Erdos883.AsymPlateau

/-!
# `Z1 ∪ Z2 = ∅` below `P7 = 37,182,145` (L14)

* `sorted_prod_ge` : exchange lemma — for a set `S` of primes `≥ lo` and a reference list `R`
  that lists all primes `≥ lo` in increasing order (completeness hypothesis, decidable),
  `∏_{i < |S|} f(R_i) ≤ ∏_{p ∈ S} f(p)` for `f` monotone and nonnegative.
* `rho5_ge_half` : `ρ₅(x) ≥ 1/2` for `0 < x < P7` (at most 6 primes `≥ 5`, `ρ ≥ 0.51307`);
* `hTail_ge`     : `h(x) ≥ 9/10` for `0 < x < 37·41·43·47·53 = 162,490,421`;
* `not_Zexc`     : `x ∉ Z1 ∪ Z2` for `0 < x < P7` (manuscript Lemma 8.5 and U4's side fact).
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve

theorem sorted_prod_ge (Rf : ℕ → ℕ) (Kl lo : ℕ)
    (hcomp : ∀ i < Kl, ∀ p < Rf i, lo ≤ p → p.Prime → ∃ j < i, Rf j = p)
    (f : ℕ → ℚ) (hf0 : ∀ p, lo ≤ p → 0 ≤ f p) (hfm : ∀ a b, lo ≤ a → a ≤ b → f a ≤ f b)
    (hRlo : ∀ i < Kl, lo ≤ Rf i) :
    ∀ (w : ℕ) (S : Finset ℕ), S.card = w → (∀ p ∈ S, p.Prime ∧ lo ≤ p) → w ≤ Kl →
      ∏ i ∈ range w, f (Rf i) ≤ ∏ p ∈ S, f p := by
  intro w
  induction w with
  | zero => intro S hS _ _; rw [card_eq_zero] at hS; subst hS; simp
  | succ w ih =>
    intro S hS hP hw
    have hne : S.Nonempty := by rw [← card_pos]; omega
    set p := S.max' hne
    have hp : p ∈ S := max'_mem S hne
    have hle : Rf w ≤ p := by
      by_contra hlt
      push Not at hlt
      have hsub : S ⊆ (range w).image Rf := by
        intro q hq
        have hqp : q ≤ p := le_max' S q hq
        obtain ⟨j, hj, hjq⟩ := hcomp w (by omega) q (by omega) (hP q hq).2 (hP q hq).1
        exact mem_image.2 ⟨j, mem_range.2 hj, hjq⟩
      have := card_le_card hsub
      have := card_image_le (s := range w) (f := Rf)
      rw [card_range] at this
      omega
    have hS' : (S.erase p).card = w := by rw [card_erase_of_mem hp]; omega
    have ih' := ih (S.erase p) hS' (fun q hq => hP q (mem_of_mem_erase hq)) (by omega)
    rw [prod_range_succ, ← mul_prod_erase S f hp]
    have h1 : f (Rf w) ≤ f p := hfm _ _ (hRlo w (by omega)) hle
    have h2 : 0 ≤ f (Rf w) := hf0 _ (hRlo w (by omega))
    have h3 : 0 ≤ ∏ q ∈ S.erase p, f q :=
      prod_nonneg (fun q hq => hf0 q (hP q (mem_of_mem_erase hq)).2)
    calc (∏ i ∈ range w, f (Rf i)) * f (Rf w) ≤ (∏ q ∈ S.erase p, f q) * f (Rf w) :=
          mul_le_mul_of_nonneg_right ih' h2
      _ ≤ (∏ q ∈ S.erase p, f q) * f p := mul_le_mul_of_nonneg_left h1 h3
      _ = f p * ∏ q ∈ S.erase p, f q := by ring

/-- `1 - 1/p` is monotone and nonnegative on `p ≥ 1`. -/
lemma om_mono (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : 1 - 1 / (a:ℚ) ≤ 1 - 1 / (b:ℚ) := by
  have ha' : (1:ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (a:ℚ) ≤ b := by exact_mod_cast hab
  have : 1 / (b:ℚ) ≤ 1 / (a:ℚ) := one_div_le_one_div_of_le (by linarith) hb'
  linarith

lemma om_nonneg (a : ℕ) (ha : 1 ≤ a) : 0 ≤ 1 - 1 / (a:ℚ) := by
  have ha' : (1:ℚ) ≤ a := by exact_mod_cast ha
  have : 1 / (a:ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact ha'
  linarith

lemma om_le_one (a : ℕ) : 1 - 1 / (a:ℚ) ≤ 1 := by
  have : 0 ≤ 1 / (a:ℚ) := by positivity
  linarith

/-- The primes `> 31`, first five. -/
def Rt (i : ℕ) : ℕ := [37, 41, 43, 47, 53].getD i 1

theorem Rt_complete : ∀ i < 5, ∀ p < Rt i, 32 ≤ p → p.Prime → ∃ j < i, Rt j = p := by
  decide +kernel

theorem L_ge5 : ∀ i < K, 5 ≤ L i := by decide +kernel

theorem rho5_ge_half {x : ℕ} (hx0 : x ≠ 0) (hx : x < 37182145) : 1 / 2 ≤ rho5 x := by
  set S := P5 x with hSdef
  have hcard : S.card ≤ 6 := by
    by_contra h
    push Not at h
    obtain ⟨C, hCS, hCc⟩ := exists_subset_card_eq (show 7 ≤ S.card by omega)
    have h1 := prod_ge_Lprod (C := C) (m := 7) (by decide) (fun p hp => P5_prime5 x p (hCS hp)) hCc
    rw [L7] at h1
    have h2 := prod_P5_le hx0 hCS
    omega
  have hmain := sorted_prod_ge L K 5 L_complete (fun p => 1 - 1 / (p:ℚ))
    (fun p hp => om_nonneg p (by omega)) (fun a b ha hab => om_mono a b (by omega) hab)
    L_ge5 S.card S rfl (P5_prime5 x) (by unfold K; omega)
  have hval : ∀ w ≤ 6, (1 / 2 : ℚ) ≤ ∏ i ∈ range w, (1 - 1 / ((L i : ℕ) : ℚ)) := by
    intro w hw
    interval_cases w <;> norm_num [Finset.prod_range_succ, L, Llist]
  have : rho5 x = ∏ p ∈ S, (1 - 1 / (p:ℚ)) := rfl
  rw [this]
  exact (hval _ hcard).trans hmain

theorem hTail_ge {x : ℕ} (hx0 : x ≠ 0) (hx : x < 162490421) : 9 / 10 ≤ hTail x := by
  set S := (P5 x).filter (31 < ·) with hSdef
  have hSP : ∀ p ∈ S, p.Prime ∧ 32 ≤ p := fun p hp =>
    ⟨(P5_prime5 x p (mem_filter.1 hp).1).1, (mem_filter.1 hp).2⟩
  have hcard : S.card ≤ 4 := by
    by_contra h
    push Not at h
    obtain ⟨C, hCS, hCc⟩ := exists_subset_card_eq (show 5 ≤ S.card by omega)
    have h1 := sorted_prod_ge Rt 5 32 Rt_complete (fun p => (p:ℚ)) (fun p _ => by positivity)
      (fun a b _ hab => by exact_mod_cast hab) (by decide) 5 C hCc
      (fun p hp => hSP p (hCS hp)) (le_refl _)
    have h2 := prod_P5_le hx0 (hCS.trans (filter_subset _ _))
    have h3 : (∏ i ∈ range 5, ((Rt i : ℕ) : ℚ)) = 162490421 := by
      norm_num [Finset.prod_range_succ, Rt]
    rw [h3] at h1
    have h2' : (∏ p ∈ C, (p:ℚ)) ≤ x := by rw [← Nat.cast_prod]; exact_mod_cast h2
    have hx' : (x:ℚ) < 162490421 := by exact_mod_cast hx
    linarith
  have hmain := sorted_prod_ge Rt 5 32 Rt_complete (fun p => 1 - 1 / (p:ℚ))
    (fun p hp => om_nonneg p (by omega)) (fun a b ha hab => om_mono a b (by omega) hab)
    (by decide) S.card S rfl hSP (by omega)
  have hval : ∀ w ≤ 4, (9 / 10 : ℚ) ≤ ∏ i ∈ range w, (1 - 1 / ((Rt i : ℕ) : ℚ)) := by
    intro w hw
    interval_cases w <;> norm_num [Finset.prod_range_succ, Rt]
  have : hTail x = ∏ p ∈ S, (1 - 1 / (p:ℚ)) := rfl
  rw [this]
  exact (hval _ hcard).trans hmain

/-- **`Z1 ∪ Z2` is empty below `P7`.** -/
theorem not_Zexc {x : ℕ} (hx0 : x ≠ 0) (hx : x < 37182145) : ¬ Zexc x := by
  unfold Zexc
  push Not
  exact ⟨rho5_ge_half hx0 hx, hTail_ge hx0 (by omega)⟩

/-- Below `P7` all atom bounds hold with any nonnegative constants. -/
theorem zbound_small {n : ℕ} (hn : n < 37182145) (ε c : ℚ) (hε : 0 ≤ ε) (hc : 0 ≤ c) :
    ZBoundAt n ε c := by
  have e1 : ∀ (P : ℕ → Prop) [DecidablePred P], #{x ∈ Icc 1 n | P x ∧ Zexc x} = 0 := by
    intro P _
    rw [card_eq_zero]
    apply filter_false_of_mem
    intro x hx ⟨_, hZ⟩
    have := (mem_Icc.1 hx)
    exact not_Zexc (by omega) (by omega) hZ
  have e2 : ∀ (P : ℕ → Prop) [DecidablePred P], #{x ∈ Icc 1 n | P x ∧ rho5 x < 1 / 2} = 0 := by
    intro P _
    rw [card_eq_zero]
    apply filter_false_of_mem
    intro x hx ⟨_, h⟩
    have := (mem_Icc.1 hx)
    have := rho5_ge_half (x := x) (by omega) (by omega)
    linarith
  have hn' : (0:ℚ) ≤ n := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; push_cast; positivity
  · rw [e1]; push_cast; positivity
  · rw [e2]; push_cast; positivity
  · rw [e2]; push_cast; positivity

end Erdos883.Asym
