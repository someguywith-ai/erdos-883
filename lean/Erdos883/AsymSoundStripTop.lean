import Erdos883.AsymSoundSW
import Erdos883.AsymSoundKTop

/-!
# Asymptotic soundness (G1): `RegimeStrip` below `P7`, from strip certificates

One interval `IS = [81578, 37182144]` with `e = 2048` (`W₂ ≤ 11` up to `P7`: the first twelve
primes `≥ 5` cannot be split into two parts of product `≤ 37182144`) and `W = 6`; the coarse CRT
table model `mdlA IS` (valid below `P7`); F5's strip argument for any `W` (`stripSound_ivW`).

`regimeStrip_lt_P7_of` reduces `RegimeStrip` on `81578 ≤ n < P7` to the 19 strip certificates
`StripPasses IS (mdlA IS) ia` (kernel checks in `AsymSoundCerts/AS*.lean`).
-/

set_option maxRecDepth 100000

namespace Erdos883.AsymSound

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym Erdos883.Mid

/-- The strip interval. -/
def IS : Iv := ⟨81578, 37182144, 2048, 6⟩

theorem not_split_37182144 : ¬ Split 37182144 12 := by decide +kernel

theorem IS_consts : IvConstsOK IS := by
  refine ⟨fun a b ha hb haN hbN => ?_, fun a ha haN => omega_one_le6 (by show (37182144 : ℕ) < 37182145; norm_num) a ha haN⟩
  have := omega_pair_le (n := 37182144) (m := 12) (by decide) not_split_37182144 le_rfl
    a b ha hb haN hbN
  exact pow_le_of_omega (W := 11) (by omega) (by show 2 ^ 11 ≤ 2048; norm_num)

/-- **`RegimeStrip` for `81578 ≤ n < P7`, given the strip certificates.** -/
theorem regimeStrip_lt_P7_of (hcert : ∀ ia, 1 ≤ ia → ia ≤ 19 → StripPasses IS (mdlA IS) ia) :
    ∀ n, n0 ≤ n → n < P7 → ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic →
      StripBox ia ib ic → InBox n A m ia ib ic → HasCycle A (2 * m + 1) := by
  intro n hn hP A m hI ia ib ic hG hS hB
  have hn' : InIv IS n := ⟨by unfold n0 at hn; show 81578 ≤ n; omega,
    by unfold P7 at hP; show n ≤ 37182144; omega⟩
  obtain ⟨hib, hic⟩ := hS
  have hia19 : ia ≤ 19 := by have := hG.2.2.2.1; omega
  have h20 : (ia + 1) * n ≤ 20 * n := Nat.mul_le_mul_right n (by omega)
  have h20' : (ib + 1) * n ≤ 20 * n := Nat.mul_le_mul_right n (by omega)
  have h3k : 3 * kA A ≤ n := by have := hB.2.1; omega
  have h6r : 6 * Rr n A ≤ n := by have := hB.2.2.2.1; omega
  exact hasCycle_of_supplies lemmaGStatement_holds
    (stripSound_ivW IS_consts (by decide) (by decide) (by norm_num [IS])
      (mdlA_valid (by decide) (by decide)) hG ⟨hib, hic⟩ (hcert ia hG.1 hia19) hn' hI h3k h6r hB)

end Erdos883.AsymSound
