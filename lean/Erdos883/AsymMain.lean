import Erdos883.AsymZexc
import Erdos883.AsymRankinNum

/-!
# Asymptotic certificate: assembly (L14)

* `plateauCover_holds : PlateauCover` — fully proved (W2/W breakpoints, the infinite tail,
  `Z1 ∪ Z2 = ∅` below `P7`, kernel-checked Rankin constants above).
* `regimeBox_holds_of` : `BoxCertificates → BoxSound → RegimeBox`.
* `asymTop_of_remaining` : **`AsymTop` (every `n ≥ 81,578`) from the five remaining
  propositions** `RegimeSmallKappa`, `RegimeStrip`, `RegimeBoundary`, `BoxCertificates`,
  `BoxSound`. Everything else on the path (reduction to `|A| = f(n)+1`, the triangle case,
  the box cover of the parameter space, Lemma G and cycle assembly, plateau cover) is proved.
-/

namespace Erdos883.Asym

theorem zbound_tail (n : ℕ) : ZBoundAt n Ktail.eps (Ktail.tail / 24) := by
  have hZ := rankinZ_proved n
  have hH := rankinHalf_proved n
  have hn : (0:ℚ) ≤ n := by positivity
  have e1 : Ktail.eps = 1 / 10 ^ 4 := rfl
  have e2 : Ktail.tail = 1 / 10 ^ 3 := rfl
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hZ.1.trans ?_; nlinarith
  · refine hZ.2.trans ?_; nlinarith
  · refine hH.1.trans ?_; nlinarith
  · refine hH.2.trans ?_; nlinarith

theorem plateauCover_holds : PlateauCover :=
  plateauCover_of plateauTail_holds
    (fun n _ hn => zbound_small (by omega) _ _ (by norm_num [K1]) (by norm_num [K1]))
    (fun n _ => zbound_tail n)

theorem regimeBox_holds_of (hcert : BoxCertificates) (hsound : BoxSound) : RegimeBox :=
  boxReduction_holds hcert hsound plateauCover_holds

/-- **Main assembly.** -/
theorem asymTop_of_remaining (hS : RegimeSmallKappa) (hSt : RegimeStrip)
    (hBd : RegimeBoundary) (hcert : BoxCertificates) (hsound : BoxSound) : AsymTop :=
  asymReduction_holds hS hSt (regimeBox_holds_of hcert hsound) hBd

end Erdos883.Asym
