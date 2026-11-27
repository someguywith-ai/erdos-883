import Erdos883.AsymMain

/-!
# Asymptotic certificate: the boundary regime (L15, from M3's `agents/m3/m3_boundary.tex`)

* `hasCycle_of_units_prefix` : if `1, 5, 7, 11, …, 6m+1` (`cᵢ = 3i + 1 + (i mod 2)`, `i ≤ 2m`)
  all lie in `A`, then `G(A)` has a `C_{2m+1}` (consecutive units differ by 2 or 4).
* `caseK` : **unconditional** — every instance with `κ > 2` (`n < 3k`) contains `C_{2m+1}`.
* `caseR` : every instance with `ρ_T > 1` (`n < 6r`) contains `C_{2m+1}`, given the
  non-boundary statement at `n' = 6⌊n/6⌋ + 2`.
* `regimeBoundary_of` : `RegimeSmallKappa → RegimeStrip → RegimeBox → RegimeBoundary`.
* `asymTop_of_remaining'` : `AsymTop` from `RegimeSmallKappa`, `RegimeStrip`,
  `BoxCertificates`, `BoxSound` (the boundary hypothesis is dropped).
-/

namespace Erdos883.Asym

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn

/-! ## Counting -/

theorem card_uns_eq (n : ℕ) : (uns n).card = (n + 5) / 6 + (n + 1) / 6 := by
  unfold uns; rw [card_filter_Icc_eq]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [range'_succ, List.filter_append, List.length_append, ih]
    by_cases h : ((k + 1) % 6 = 1 ∨ (k + 1) % 6 = 5) <;> simp [h] <;> omega

lemma filterU_subset_uns {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : A.filter IsU ⊆ uns n := by
  intro x hx
  rw [mem_filter] at hx
  unfold uns; rw [mem_filter]
  exact ⟨hA hx.1, hx.2⟩

/-- If `3k > n` then every unit `≤ n` lies in `A`. -/
lemma unit_mem_of_large {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (h : n < 3 * kA A)
    {x : ℕ} (hx : x ∈ uns n) : x ∈ A := by
  by_contra hxA
  have hsub : A.filter IsU ⊆ (uns n).erase x := by
    intro y hy
    rw [mem_erase]
    refine ⟨?_, filterU_subset_uns hA hy⟩
    rintro rfl; exact hxA (mem_filter.1 hy).1
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hx, card_uns_eq] at h1
  unfold kA at h
  omega

/-! ## Case K -/

/-- The `i`-th unit: `cᵢ = 3i + 1 + (i mod 2)` (`1, 5, 7, 11, …`). -/
def cU (i : ℕ) : ℕ := 3 * i + 1 + i % 2

lemma coprime_add_of_odd {a d : ℕ} (ha : a % 2 = 1) (hd : d = 2 ∨ d = 4) :
    Nat.Coprime a (a + d) := by
  rw [Nat.coprime_self_add_right]
  have h2 : Nat.Coprime a 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  rcases hd with rfl | rfl
  · exact h2
  · exact Nat.Coprime.mul_right h2 h2

lemma cU_succ_coprime (i : ℕ) : Nat.Coprime (cU i) (cU (i + 1)) := by
  unfold cU
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have e : 3 * (i + 1) + 1 + (i + 1) % 2 = (3 * i + 1 + i % 2) + 4 := by omega
    rw [e]; exact coprime_add_of_odd (by omega) (Or.inr rfl)
  · have e : 3 * (i + 1) + 1 + (i + 1) % 2 = (3 * i + 1 + i % 2) + 2 := by omega
    rw [e]; exact coprime_add_of_odd (by omega) (Or.inl rfl)

/-- **Explicit cycle on the first `2m+1` units.** -/
theorem hasCycle_of_units_prefix {A : Finset ℕ} {m : ℕ}
    (h : ∀ i ≤ 2 * m, 3 * i + 1 + i % 2 ∈ A) : HasCycle A (2 * m + 1) := by
  refine ⟨fun i => cU i, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [cU] at hij
    exact Fin.ext (by omega)
  · intro i; exact h i (by omega)
  · intro i
    show Nat.Coprime (cU i) (cU (finRotate (2 * m).succ i))
    rw [coe_finRotate]
    split_ifs with hl
    · show Nat.Coprime (cU i) (cU 0)
      simp [cU]
    · exact cU_succ_coprime i

/-- **Case K (unconditional)**: an instance with `κ > 2` contains `C_{2m+1}`. -/
theorem caseK {n : ℕ} {A : Finset ℕ} {m : ℕ} (hI : Inst n A m) (h : n < 3 * kA A) :
    HasCycle A (2 * m + 1) := by
  obtain ⟨hA, -, -, hmn⟩ := hI
  have hk : kA A ≤ (n + 5) / 6 + (n + 1) / 6 := by
    rw [← card_uns_eq]; exact card_le_card (filterU_subset_uns hA)
  have h6 : 6 * m + 1 ≤ n := by omega
  apply hasCycle_of_units_prefix
  intro i hi
  apply unit_mem_of_large hA h
  unfold uns; rw [mem_filter, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, by omega⟩

/-! ## Case R -/

/-- **Case R (reduction)**: an instance with `ρ_T > 1` contains `C_{2m+1}`, given the
non-boundary statement at `n' = 6⌊n/6⌋ + 2`. -/
theorem caseR {n : ℕ} {A : Finset ℕ} {m : ℕ} (hI : Inst n A m) (h : n < 6 * Rr n A)
    (hNB : ∀ A'', Inst (6 * (n / 6) + 2) A'' m →
      3 * kA A'' ≤ 6 * (n / 6) + 2 → 6 * Rr (6 * (n / 6) + 2) A'' ≤ 6 * (n / 6) + 2 →
      HasCycle A'' (2 * m + 1)) :
    HasCycle A (2 * m + 1) := by
  obtain ⟨hA, hc, hm2, hmn⟩ := hI
  obtain ⟨n', hn'⟩ : ∃ n', n' = 6 * (n / 6) + 2 := ⟨_, rfl⟩
  rw [← hn'] at hNB
  -- all of `T` is deleted and `n % 6 ∈ {3,4,5}`
  have hR : Rr n A ≤ (n + 3) / 6 := by
    unfold Rr; rw [← card_tts]; exact card_le_card sdiff_subset
  have hTA : ∀ x ∈ tts n, x ∉ A := by
    intro x hx hxA
    have hsub : tts n \ A ⊆ (tts n).erase x := by
      intro y hy
      rw [mem_sdiff] at hy
      rw [mem_erase]
      exact ⟨by rintro rfl; exact hy.2 hxA, hy.1⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hx, card_tts] at h1
    unfold Rr at h
    omega
  have hb : 3 ≤ n % 6 := by omega
  -- the restriction `A' = A ∩ [1, n']`
  have hhi : A.filter (fun x => ¬ x ≤ n') ⊆ Icc (n' + 2) n := by
    intro x hx
    rw [mem_filter] at hx
    have hx1 := mem_Icc.1 (hA hx.1)
    rw [mem_Icc]
    refine ⟨?_, hx1.2⟩
    by_contra hlt
    have hx3 : x = n' + 1 := by omega
    exact hTA x (by unfold tts; rw [mem_filter, mem_Icc]; omega) hx.1
  have hcard := card_filter_add_card_filter_not (s := A) (fun x => x ≤ n')
  have hhic := card_le_card hhi
  rw [Nat.card_Icc] at hhic
  have hfn : f n' + 1 ≤ (A.filter (fun x => x ≤ n')).card := by
    have e1 : f n = n / 2 + n / 3 - n / 6 := rfl
    have e2 : f n' = n' / 2 + n' / 3 - n' / 6 := rfl
    omega
  obtain ⟨A'', hA''A', hA''c⟩ := exists_subset_card_eq hfn
  have hA''A : A'' ⊆ A := hA''A'.trans (filter_subset _ _)
  apply hasCycle_mono' hA''A
  have hA''sub : A'' ⊆ Icc 1 n' := by
    intro x hx
    have h1 := hA''A' hx
    rw [mem_filter] at h1
    have h2 := mem_Icc.1 (hA h1.1)
    exact mem_Icc.2 ⟨h2.1, h1.2⟩
  have hI'' : Inst n' A'' m := ⟨hA''sub, hA''c, hm2, by omega⟩
  by_cases hK : n' < 3 * kA A''
  · exact caseK hI'' hK
  · refine hNB A'' hI'' (by omega) ?_
    have : Rr n' A'' ≤ (n' + 3) / 6 := by
      unfold Rr; rw [← card_tts]; exact card_le_card sdiff_subset
    omega

/-! ## The regime -/

/-- The non-boundary statement at every `N ≥ n0`, from the three other regimes. -/
theorem nonBoundary_of (hS : RegimeSmallKappa) (hSt : RegimeStrip) (hB : RegimeBox)
    {N : ℕ} (hN : n0 ≤ N) (A : Finset ℕ) (m : ℕ) (hI : Inst N A m)
    (hk : 3 * kA A ≤ N) (hr : 6 * Rr N A ≤ N) : HasCycle A (2 * m + 1) := by
  have hN0 : 0 < N := by unfold n0 at hN; omega
  by_cases hsmall : 120 * kA A < N
  · exact hS N hN A m hI hsmall
  push Not at hsmall
  obtain ⟨ia, ib, ic, hg, hin⟩ := exists_box N A m hN0 hI hsmall hk hr
  by_cases hstrip : StripBox ia ib ic
  · exact hSt N hN A m hI ia ib ic hg hstrip hin
  · exact hB N hN A m hI ia ib ic hg hstrip hin

/-- **The boundary regime follows from the other three.** -/
theorem regimeBoundary_of (hS : RegimeSmallKappa) (hSt : RegimeStrip) (hB : RegimeBox) :
    RegimeBoundary := by
  intro n hn A m hI hbd
  rcases hbd with hK | hR
  · exact caseK hI hK
  · have hR' : Rr n A ≤ (n + 3) / 6 := by
      unfold Rr; rw [← card_tts]; exact card_le_card sdiff_subset
    have hn' : n0 ≤ 6 * (n / 6) + 2 := by unfold n0 at hn ⊢; omega
    exact caseR hI hR (fun A'' hI'' hk hr => nonBoundary_of hS hSt hB hn' A'' m hI'' hk hr)

/-- **Main assembly without the boundary hypothesis.** -/
theorem asymTop_of_remaining' (hS : RegimeSmallKappa) (hSt : RegimeStrip)
    (hcert : BoxCertificates) (hsound : BoxSound) : AsymTop :=
  asymTop_of_remaining hS hSt (regimeBoundary_of hS hSt (regimeBox_holds_of hcert hsound))
    hcert hsound

end Erdos883.Asym
