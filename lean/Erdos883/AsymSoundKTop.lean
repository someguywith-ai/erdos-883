import Erdos883.AsymSoundK
import Erdos883.AsymSoundTab
import Erdos883.AsymPlateau
import Erdos883.MidCertLib

/-!
# Asymptotic soundness (G1): `RegimeSmallKappa` below `P7`

The mid-range small-`κ` argument (F4's `smallk_core`, here `smallk_coreW` for any `W ≥ 1`) run on
five intervals covering `[81578, P7)`, with the coarse CRT table model `mdlA` (valid below `P7`,
`AsymSoundTab.mdlA_valid`) and kernel-checked small-`κ` certificates (`M = 4` cells everywhere).

* `ivA`, `ivA_consts` : the intervals and the honesty of their constants `e`, `W`
  (plateau breakpoints of `AsymReduce`; on `[7159295, P7)` from `plateauTail_holds`).
* `smallkA` : the certificates.
* `regimeSmallKappa_lt_P7` : `RegimeSmallKappa` restricted to `n < P7 = 37,182,145`.
-/

set_option maxRecDepth 100000

namespace Erdos883.AsymSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid

/-- The five intervals covering `[81578, P7)`: `(N₁, N₂, e, W)`. -/
def ivA : List Iv :=
  [⟨81578, 187890, 256, 5⟩, ⟨187891, 1113958, 512, 5⟩, ⟨1113959, 1616614, 1024, 5⟩,
   ⟨1616615, 7159294, 1024, 6⟩, ⟨7159295, 37182144, 8192, 6⟩]

lemma pow_le_of_omega {w W e : ℕ} (h : w + 1 ≤ W + 1) (he : 2 ^ W ≤ e) : 2 ^ w ≤ e :=
  (Nat.pow_le_pow_right (by norm_num) (by omega)).trans he

theorem ivA_consts : ∀ I ∈ ivA, IvConstsOK I := by
  intro I hI
  simp only [ivA, List.mem_cons, List.mem_nil_iff, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun a b ha hb haN hbN => ?_, fun a ha haN => omega_one_le5 (by norm_num) a ha haN⟩
    have := omega_pair_le (n := 187890) (by decide) not_split_187890 le_rfl a b ha hb haN hbN
    exact pow_le_of_omega (W := 8) (by omega) (by norm_num)
  · refine ⟨fun a b ha hb haN hbN => ?_, fun a ha haN => omega_one_le5 (by norm_num) a ha haN⟩
    have := omega_pair_le (n := 1113958) (by decide) not_split_1113958 le_rfl a b ha hb haN hbN
    exact pow_le_of_omega (W := 9) (by omega) (by norm_num)
  · refine ⟨fun a b ha hb haN hbN => ?_, fun a ha haN => omega_one_le5 (by norm_num) a ha haN⟩
    have := omega_pair_le (n := 1616614) (by decide) not_split_7159294 (by norm_num)
      a b ha hb haN hbN
    exact pow_le_of_omega (W := 10) (by omega) (by norm_num)
  · refine ⟨fun a b ha hb haN hbN => ?_, fun a ha haN => omega_one_le6 (by norm_num) a ha haN⟩
    have := omega_pair_le (n := 7159294) (by decide) not_split_7159294 le_rfl a b ha hb haN hbN
    exact pow_le_of_omega (W := 10) (by omega) (by norm_num)
  · refine ⟨fun a b ha hb haN hbN => ?_, fun a ha haN => omega_one_le6 (by norm_num) a ha haN⟩
    have h := (plateauTail_holds 37182144 (by norm_num)).1 a b ha hb haN hbN
    have h' : ((2 ^ omega5 (a * b) : ℕ) : ℚ) * 7159295 ≤ 2048 * 37182144 := by
      push_cast; exact_mod_cast h
    have h2 : 2 ^ omega5 (a * b) * 7159295 ≤ 2048 * 37182144 := by exact_mod_cast h'
    have h3 : 2 ^ omega5 (a * b) < 2 ^ 14 := by norm_num; omega
    have h4 : omega5 (a * b) < 14 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    exact pow_le_of_omega (W := 13) (by omega) (by norm_num)

theorem ivA_facts : ∀ I ∈ ivA, 81578 ≤ I.N1 ∧ I.N1 ≤ I.N2 ∧ I.N2 < 37182145 ∧ 1 ≤ I.W := by
  intro I hI
  simp only [ivA, List.mem_cons, List.mem_nil_iff, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl <;> decide

theorem ivA_cover (n : ℕ) (h1 : 81578 ≤ n) (h2 : n < 37182145) : ∃ I ∈ ivA, InIv I n := by
  unfold InIv
  by_cases a1 : n ≤ 187890
  · exact ⟨(⟨81578, 187890, 256, 5⟩ : Iv), by simp [ivA], show 81578 ≤ n by omega, show n ≤ 187890 by omega⟩
  by_cases a2 : n ≤ 1113958
  · exact ⟨(⟨187891, 1113958, 512, 5⟩ : Iv), by simp [ivA], show 187891 ≤ n by omega, show n ≤ 1113958 by omega⟩
  by_cases a3 : n ≤ 1616614
  · exact ⟨(⟨1113959, 1616614, 1024, 5⟩ : Iv), by simp [ivA], show 1113959 ≤ n by omega, show n ≤ 1616614 by omega⟩
  by_cases a4 : n ≤ 7159294
  · exact ⟨(⟨1616615, 7159294, 1024, 6⟩ : Iv), by simp [ivA], show 1616615 ≤ n by omega, show n ≤ 7159294 by omega⟩
  · exact ⟨(⟨7159295, 37182144, 8192, 6⟩ : Iv), by simp [ivA], show 7159295 ≤ n by omega, show n ≤ 37182144 by omega⟩

/-! ## Certificates (`M = 4` cells, kernel-checked) -/

/-- One interval's ten small-`κ` sub-boxes with `M = 4`. -/
def smallkAll (I : Iv) : Bool :=
  (List.range 10).all fun i =>
    smallkSubG (fastSlackI I) I (mdlA I) 4 ((i : ℚ) / 200) (min ((i : ℚ) / 200 + 1 / 200) H)

theorem smallk_of_all {I : Iv} (h : smallkAll I = true) : SmallkPasses I (mdlA I) :=
  smallkPasses_of_fast (fun i hi => ⟨4, by
    unfold smallkAll at h
    rw [List.all_eq_true] at h
    exact h i (List.mem_range.2 hi)⟩)

theorem cA1 : smallkAll ⟨81578, 187890, 256, 5⟩ = true := by decide +kernel
theorem cA2 : smallkAll ⟨187891, 1113958, 512, 5⟩ = true := by decide +kernel
theorem cA3 : smallkAll ⟨1113959, 1616614, 1024, 5⟩ = true := by decide +kernel
theorem cA4 : smallkAll ⟨1616615, 7159294, 1024, 6⟩ = true := by decide +kernel
theorem cA5 : smallkAll ⟨7159295, 37182144, 8192, 6⟩ = true := by decide +kernel

theorem smallkA : ∀ I ∈ ivA, SmallkPasses I (mdlA I) := by
  intro I hI
  simp only [ivA, List.mem_cons, List.mem_nil_iff, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl
  exacts [smallk_of_all cA1, smallk_of_all cA2, smallk_of_all cA3, smallk_of_all cA4,
    smallk_of_all cA5]

/-! ## The regime below `P7` -/

/-- Small-`κ` soundness on one interval (F4's assembly with `smallk_coreW`). -/
theorem smallk_sound_iv {I : Iv} (hC : IvConstsOK I) (hN1 : 4801 ≤ I.N1) (hW : 1 ≤ I.W)
    {mdl : Model} (hV : ModelValid I mdl) (hP : SmallkPasses I mdl)
    {n : ℕ} (hn : InIv I n) {A : Finset ℕ} {m : ℕ} (hInst : Inst n A m) (hk : 120 * kA A < n) :
    Supplies A m := by
  have hnpos : 0 < n := by have := hn.1; omega
  set r := Rr n A with hrdef
  set i := 1200 * r / n with hidef
  have hi1 : i * n ≤ 1200 * r := Nat.div_mul_le_self _ _
  have hi2 : 1200 * r < n * (i + 1) := Nat.lt_mul_div_succ _ hnpos
  have hDr := Link.Dd_eq hInst.1 hInst.2.1
  have hi10 : i < 10 := by
    have h1 : i * n < 10 * n := by
      calc i * n ≤ 1200 * r := hi1
        _ < 10 * n := by omega
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨M, hM⟩ := hP i hi10
  obtain ⟨hM2, hMw, h1, h2, h3⟩ := MidSound.smallkSubG_spec hM
  have hrh : min ((i : ℚ) / 200 + 1 / 200) Mid.H = ((i : ℚ) + 1) / 200 := by
    have : ((i : ℚ) + 1) ≤ 10 := by exact_mod_cast hi10
    rw [min_eq_left (by unfold Mid.H; linarith)]; ring
  rw [hrh] at h1 h2 h3 hMw
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  refine smallk_coreW hC hN1 hW hV hn hInst hk (rl := (i : ℚ) / 200) (rh := ((i : ℚ) + 1) / 200)
    (by positivity) ?_ ?_ hM2 (by linarith) h1 h2 h3
  · have : ((i * n : ℕ) : ℚ) ≤ ((1200 * r : ℕ) : ℚ) := by exact_mod_cast hi1
    push_cast at this
    linarith
  · have : ((1200 * r : ℕ) : ℚ) < ((n * (i + 1) : ℕ) : ℚ) := by exact_mod_cast hi2
    push_cast at this
    linarith

/-- **`RegimeSmallKappa` for `81578 ≤ n < P7`.** -/
theorem regimeSmallKappa_lt_P7 :
    ∀ n, n0 ≤ n → n < P7 → ∀ A m, Inst n A m → 120 * kA A < n → HasCycle A (2 * m + 1) := by
  intro n hn hP A m hI hk
  obtain ⟨I, hIA, hnI⟩ := ivA_cover n (by unfold n0 at hn; omega) (by unfold P7 at hP; omega)
  obtain ⟨hN1, -, hN2, hW⟩ := ivA_facts I hIA
  exact hasCycle_of_supplies lemmaGStatement_holds
    (smallk_sound_iv (ivA_consts I hIA) (by omega) hW (mdlA_valid (by omega) hN2)
      (smallkA I hIA) hnI hI hk)

end Erdos883.AsymSound
