import Erdos883.AsymBoxSound

/-!
# BoxSound (G3): the five plateaus below `P7`, and the reduction of `BoxSound` to its tail

* `boxSound_lt_P7` : `BoxSound` restricted to `n < P7` (no use of `ZBoundAt`).
* `BoxSoundTail` : the remaining part, `n ≥ P7` (Theorem Z2 territory).
* `boxSound_of_tail : BoxSoundTail → BoxSound`.
-/

namespace Erdos883.AsymBoxG

open Finset Erdos883.Sieve Erdos883.Assembly Erdos883.Cn Erdos883.Asym

/-- **`BoxSound` for `n < P7`.** -/
theorem boxSound_lt_P7 : ∀ p ∈ plateaus, Box.boxCertAt p.1 p.2.1 p.2.2.1 p.2.2.2 [400, 200, 100, 50] →
    ∀ n : ℕ, p.2.1 ≤ n → n < P7 → PlateauOK n p.2.1 p.2.2.1 p.2.2.2 →
      ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic →
        InBox n A m ia ib ic → Supplies A m := by
  intro p hp hcert n hn hnP hP A m hI ia ib ic hG hNS hB
  simp only [plateaus, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals
    exact boxSound_lt_P7_gen _ _ _ _ rfl rfl (by norm_num [K1, Ktail]) (by norm_num [K1, Ktail])
      (by norm_num [K1, Ktail]) (by norm_num [K1, Ktail]) (by norm_num) (by norm_num) (by norm_num)
      hcert n hn hnP hP A m hI ia ib ic hG hNS hB

/-- **The remaining part of `BoxSound`**: `n ≥ P7` (statement of `BoxSound` with `P7 ≤ n`). -/
def BoxSoundTail : Prop :=
  ∀ p ∈ plateaus, Box.boxCertAt p.1 p.2.1 p.2.2.1 p.2.2.2 [400, 200, 100, 50] →
    ∀ n : ℕ, p.2.1 ≤ n → P7 ≤ n → PlateauOK n p.2.1 p.2.2.1 p.2.2.2 →
      ZBoundAt n p.1.eps (p.1.tail / 24) →
      ∀ A m, Inst n A m → ∀ ia ib ic, GridBox ia ib ic → ¬ StripBox ia ib ic →
        InBox n A m ia ib ic → Supplies A m

/-- **`BoxSound` follows from its tail part.** -/
theorem boxSound_of_tail (h : BoxSoundTail) : BoxSound := by
  intro p hp hcert n hn hP hZ A m hI ia ib ic hG hNS hB
  rcases lt_or_ge n P7 with hnP | hnP
  · exact boxSound_lt_P7 p hp hcert n hn hnP hP A m hI ia ib ic hG hNS hB
  · exact h p hp hcert n hn hnP hP hZ A m hI ia ib ic hG hNS hB

end Erdos883.AsymBoxG
