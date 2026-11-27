import Erdos883.AsymZ2Model
import Erdos883.MidSoundTOnly

/-!
# Theorem Z2 (G2), part 2: the tail list `Θ` and the three-way Shift Lemma

* `goodList_of_split3` : Shift Lemma (count form) with a base list (`Δ`-good dichotomy), at most
  `S` inserted demands with `ℓ ≥ I0`, and a tail list `Θ` that is good on its own and has at most
  `Tm` members, `S + Tm ≤ Δ`, `S + Tm ≤ I0`.
* `Rcnt n s = #{x ≤ n odd class (T ∪ U) : ρ₅(x) ≤ s}` and `rcnt_bound : Rcnt n s ≤ cR n (2s)^69`.
* `tail_total` : the number of demands with a socket of `ρ₅ < 1/2` is `≤ 2 Rcnt(1/2) ≤ 2 cR n`.
* `tail_good` (**R5 Prop. 2.4, adaptive form**): if every used socket `y` with `ρ₅(y) < 1/2` has
  `D + 1 ≤ Rcnt(ρ₅ y)` (adaptive discard) and every tail demand has
  `ℓ_d ≥ (397/200) q ρ ρ' - D`, then `#{d ∈ Θ : ℓ_d ≤ v} ≤ v` for every `v`.
-/

namespace Erdos883.AsymZ2

open Finset Erdos883.Sieve Erdos883.Asym Erdos883.Assembly

/-- **Three-way Shift Lemma.** -/
theorem goodList_of_split3 {m : ℕ} {X : ℕ → Finset ℕ} {ℓ : ℕ → ℚ} (P Θ : ℕ → Prop)
    [DecidablePred P] [DecidablePred Θ] {Δ I0 : ℚ} {S Tm : ℕ}
    (hℓ : ∀ d < m, ℓ d ≤ (X d).card)
    (hbase : ∀ v : ℕ, ((range m).filter (fun d => P d ∧ ℓ d ≤ v)).card = 0 ∨
      (((range m).filter (fun d => P d ∧ ℓ d ≤ v)).card : ℚ) + Δ < v + 1)
    (hins : ∀ d < m, ¬ P d → ¬ Θ d → I0 ≤ ℓ d)
    (hS : ((range m).filter (fun d => ¬ P d ∧ ¬ Θ d)).card ≤ S)
    (hT1 : ∀ v : ℕ, ((range m).filter (fun d => Θ d ∧ ℓ d ≤ v)).card ≤ v)
    (hT2 : ((range m).filter (fun d => Θ d)).card ≤ Tm)
    (hSΔ : ((S + Tm : ℕ) : ℚ) ≤ Δ) (hSI : ((S + Tm : ℕ) : ℚ) ≤ I0) :
    GoodList m (fun d => (X d).card) := by
  classical
  intro v
  show ((range m).filter fun d => (X d).card ≤ v).card ≤ v
  set Fb := (range m).filter (fun d => P d ∧ ℓ d ≤ v)
  set Fi := (range m).filter (fun d => (¬ P d ∧ ¬ Θ d) ∧ ℓ d ≤ v)
  set Ft := (range m).filter (fun d => Θ d ∧ ℓ d ≤ v)
  have hsub : ((range m).filter fun d => (X d).card ≤ v) ⊆ Fb ∪ Fi ∪ Ft := by
    intro d hd
    rw [mem_filter] at hd
    have h1 : ℓ d ≤ v := le_trans (hℓ d (mem_range.1 hd.1)) (by exact_mod_cast hd.2)
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter]
    by_cases hp : P d
    · exact Or.inl (Or.inl ⟨hd.1, hp, h1⟩)
    · by_cases ht : Θ d
      · exact Or.inr ⟨hd.1, ht, h1⟩
      · exact Or.inl (Or.inr ⟨hd.1, ⟨hp, ht⟩, h1⟩)
  have hcard : ((range m).filter fun d => (X d).card ≤ v).card ≤ Fb.card + Fi.card + Ft.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by
      have := card_union_le Fb Fi; omega))
  have hFi : Fi.card ≤ S :=
    (card_le_card (fun d hd => by
      rw [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩)).trans hS
  have hFt : Ft.card ≤ Tm :=
    (card_le_card (fun d hd => by
      rw [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩)).trans hT2
  have hFt' : Ft.card ≤ v := hT1 v
  rcases Nat.eq_zero_or_pos Fi.card with h0 | hpos
  · rcases hbase v with hb | hb
    · have : Fb.card = 0 := hb
      omega
    · have hΔ : ((Tm : ℕ) : ℚ) ≤ Δ := le_trans (by push_cast; linarith [(Nat.cast_nonneg S : (0:ℚ) ≤ S)]) hSΔ
      have hFt'' : (Ft.card : ℚ) ≤ Tm := by exact_mod_cast hFt
      have : ((Fb.card + Ft.card : ℕ) : ℚ) < v + 1 := by push_cast; linarith
      have : Fb.card + Ft.card < v + 1 := by exact_mod_cast this
      omega
  · obtain ⟨d, hd⟩ := card_pos.1 hpos
    rw [mem_filter] at hd
    have hSv : ((S + Tm : ℕ) : ℚ) ≤ v :=
      le_trans hSI (le_trans (hins d (mem_range.1 hd.1) hd.2.1.1 hd.2.1.2) hd.2.2)
    have hSv' : S + Tm ≤ v := by exact_mod_cast hSv
    rcases hbase v with hb | hb
    · have : Fb.card = 0 := hb
      omega
    · have hFi' : (Fi.card : ℚ) ≤ S := by exact_mod_cast hFi
      have hFt'' : (Ft.card : ℚ) ≤ Tm := by exact_mod_cast hFt
      have : ((Fb.card + Fi.card + Ft.card : ℕ) : ℚ) < v + 1 := by push_cast at hSΔ ⊢; linarith
      have : Fb.card + Fi.card + Ft.card < v + 1 := by exact_mod_cast this
      omega

/-! ## Rankin count of the odd population -/

/-- `Rcnt n s = #{x ∈ [1,n] : x ∈ T ∪ U, ρ₅(x) ≤ s}`. -/
def Rcnt (n : ℕ) (s : ℚ) : ℕ := #{x ∈ Icc 1 n | (IsT x ∨ IsU x) ∧ rho5 x ≤ s}

theorem rcnt_bound (n : ℕ) {s : ℚ} (hs : 0 ≤ s) : (Rcnt n s : ℚ) ≤ cR * n * (2 * s) ^ 69 :=
  rcnt_le n (fun x => IsT x ∨ IsU x) s hs

lemma rcnt_mono (n : ℕ) {s s' : ℚ} (h : s ≤ s') : Rcnt n s ≤ Rcnt n s' :=
  card_le_card (fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.trans h⟩)

/-- Socket data: `b 0, …, b m` distinct, in `[1,n]`, odd class. -/
structure Sockets (n m : ℕ) (b : ℕ → ℕ) : Prop where
  mem : ∀ i ≤ m, b i ∈ Icc 1 n
  cls : ∀ i ≤ m, IsT (b i) ∨ IsU (b i)
  inj : ∀ i ≤ m, ∀ i' ≤ m, b i = b i' → i = i'

/-- The tail predicate: demand `d` has a socket with `ρ₅ < 1/2`. -/
def TailD (b : ℕ → ℕ) (d : ℕ) : Prop := rho5 (b d) < 1 / 2 ∨ rho5 (b (d + 1)) < 1 / 2

instance (b : ℕ → ℕ) : DecidablePred (TailD b) := fun d => by unfold TailD; infer_instance

/-- Demands with a socket in a set of `Rcnt n s` odd vertices: at most `2 Rcnt n s`. -/
lemma card_socket_le {n m : ℕ} {b : ℕ → ℕ} (hB : Sockets n m b) (s : ℚ) (F : Finset ℕ)
    (hF : F ⊆ range m) (h : ∀ d ∈ F, rho5 (b d) ≤ s ∨ rho5 (b (d + 1)) ≤ s) :
    F.card ≤ 2 * Rcnt n s := by
  classical
  set Y := {x ∈ Icc 1 n | (IsT x ∨ IsU x) ∧ rho5 x ≤ s}
  have hF1 : (F.filter fun d => rho5 (b d) ≤ s).card ≤ Rcnt n s := by
    apply card_le_card_of_injOn b
    · intro d hd
      rw [coe_filter] at hd
      have hdm := mem_range.1 (hF hd.1)
      show b d ∈ Y
      rw [mem_filter]
      exact ⟨hB.mem d hdm.le, hB.cls d hdm.le, hd.2⟩
    · intro d hd d' hd' e
      rw [coe_filter] at hd hd'
      exact hB.inj d (mem_range.1 (hF hd.1)).le d' (mem_range.1 (hF hd'.1)).le e
  have hF2 : (F.filter fun d => rho5 (b (d + 1)) ≤ s).card ≤ Rcnt n s := by
    apply card_le_card_of_injOn (fun d => b (d + 1))
    · intro d hd
      rw [coe_filter] at hd
      have hdm := mem_range.1 (hF hd.1)
      show b (d + 1) ∈ Y
      rw [mem_filter]
      exact ⟨hB.mem (d + 1) hdm, hB.cls (d + 1) hdm, hd.2⟩
    · intro d hd d' hd' e
      rw [coe_filter] at hd hd'
      have := hB.inj (d + 1) (mem_range.1 (hF hd.1)) (d' + 1) (mem_range.1 (hF hd'.1)) e
      omega
  have hsub : F ⊆ (F.filter fun d => rho5 (b d) ≤ s) ∪ (F.filter fun d => rho5 (b (d + 1)) ≤ s) := by
    intro d hd
    rw [mem_union, mem_filter, mem_filter]
    rcases h d hd with h1 | h1
    · exact Or.inl ⟨hd, h1⟩
    · exact Or.inr ⟨hd, h1⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- **Size of the tail list.** -/
theorem tail_total {n m : ℕ} {b : ℕ → ℕ} (hB : Sockets n m b) :
    (((range m).filter (TailD b)).card : ℚ) ≤ 2 * cR * n := by
  have h := card_socket_le hB (1 / 2) ((range m).filter (TailD b)) (filter_subset _ _)
    (fun d hd => by
      rcases (mem_filter.1 hd).2 with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le)
  have h2 := rcnt_bound n (s := 1 / 2) (by norm_num)
  have h' : (((range m).filter (TailD b)).card : ℚ) ≤ 2 * (Rcnt n (1 / 2) : ℚ) := by
    exact_mod_cast h
  have : (2 * (1 / 2 : ℚ)) ^ 69 = 1 := by norm_num
  rw [this, mul_one] at h2
  linarith

/-- **The tail list is good on its own** (R5 Prop. 2.4 with the adaptive discard). -/
theorem tail_good {n m D : ℕ} {b : ℕ → ℕ} (hB : Sockets n m b) {ℓ : ℕ → ℚ}
    (hused : ∀ i ≤ m, rho5 (b i) < 1 / 2 → (D : ℚ) + 1 ≤ Rcnt n (rho5 (b i)))
    (hℓ : ∀ d < m, TailD b d →
      (397 / 200) * ((n : ℚ) / 6) * (rho5 (b d) * rho5 (b (d + 1))) - D ≤ ℓ d) (v : ℕ) :
    ((range m).filter (fun d => TailD b d ∧ ℓ d ≤ v)).card ≤ v := by
  classical
  set F := (range m).filter (fun d => TailD b d ∧ ℓ d ≤ v) with hFdef
  rcases F.eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty]; exact Nat.zero_le _
  -- `s d` = the smaller socket value
  set sd : ℕ → ℚ := fun d => min (rho5 (b d)) (rho5 (b (d + 1))) with hsd
  obtain ⟨d0, hd0F, hmax⟩ := F.exists_max_image sd hne
  set s := sd d0 with hs
  have hd0 := mem_filter.1 hd0F
  have hd0m := mem_range.1 hd0.1
  have hs0 : 0 ≤ s := le_min (rho5_nonneg _) (rho5_nonneg _)
  have hshalf : s < 1 / 2 := by
    rcases hd0.2.1 with h | h
    · exact lt_of_le_of_lt (min_le_left _ _) h
    · exact lt_of_le_of_lt (min_le_right _ _) h
  -- count
  have hcnt : F.card ≤ 2 * Rcnt n s := card_socket_le hB s F (filter_subset _ _)
    (fun d hd => by
      have := hmax d hd
      rcases min_choice (rho5 (b d)) (rho5 (b (d + 1))) with h | h
      · left; rw [← h]; exact this
      · right; rw [← h]; exact this)
  -- the demand `d0` gives `v ≥ ℓ d0 ≥ (397/200) q s² - D` and `D + 1 ≤ Rcnt(s)`
  have hD : (D : ℚ) + 1 ≤ Rcnt n s := by
    rcases min_choice (rho5 (b d0)) (rho5 (b (d0 + 1))) with h | h
    · have hlt : rho5 (b d0) < 1 / 2 := by rw [← h]; exact hshalf
      have := hused d0 hd0m.le hlt
      rw [hs, hsd]; simp only; rw [h]; exact this
    · have hlt : rho5 (b (d0 + 1)) < 1 / 2 := by rw [← h]; exact hshalf
      have := hused (d0 + 1) hd0m hlt
      rw [hs, hsd]; simp only; rw [h]; exact this
  have hP : s * s ≤ rho5 (b d0) * rho5 (b (d0 + 1)) :=
    mul_le_mul (min_le_left _ _) (min_le_right _ _) hs0 (rho5_nonneg _)
  have hl := hℓ d0 hd0m hd0.2.1
  have hv : ℓ d0 ≤ v := hd0.2.2
  have hR := rcnt_bound n hs0
  have hR2 : (2 * s) ^ 69 ≤ (2 * s) ^ 2 := pow69_le hs0 hshalf.le (by norm_num)
  have hn0 : (0 : ℚ) ≤ n := by positivity
  have hcR : (0 : ℚ) < cR := by unfold cR; norm_num
  have hR' : (Rcnt n s : ℚ) ≤ cR * n * (4 * (s * s)) := by
    have : cR * n * (2 * s) ^ 69 ≤ cR * n * (2 * s) ^ 2 :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    nlinarith
  have hq : (0 : ℚ) ≤ (397 / 200) * ((n : ℚ) / 6) * (rho5 (b d0) * rho5 (b (d0 + 1)) - s * s) := by
    apply mul_nonneg (by positivity); linarith
  have hcnt' : (F.card : ℚ) ≤ 2 * (Rcnt n s : ℚ) := by exact_mod_cast hcnt
  -- 3 Rcnt(s) ≤ (397/200) q s² + 1
  have hkey : 3 * (Rcnt n s : ℚ) ≤ (397 / 200) * ((n : ℚ) / 6) * (s * s) := by
    have : 3 * (cR * n * (4 * (s * s))) ≤ (397 / 200) * ((n : ℚ) / 6) * (s * s) := by
      unfold cR; nlinarith [mul_nonneg hn0 (mul_self_nonneg s)]
    linarith
  have : (F.card : ℚ) ≤ v := by nlinarith
  exact_mod_cast this

end Erdos883.AsymZ2
