import Erdos883.CnCheck

/-!
# C(n), agent L6: the statement for a single `m` (used for the new top `m` when `6 ∣ n`)
-/

namespace Erdos883
namespace Cn

open Finset Assembly

theorem statement_one_m {n m : ℕ} {C : Cert} (hv : validB n C.uL C.tL = true)
    (h1 : checkSufB (cntNC (lEv n)) (tget C.ev) C.uL 0 = true)
    (h2 : checkSufB (cntNC (lT n)) (tget C.tt) C.uL 0 = true)
    (h3 : checkSufB (cntNC (lE n)) (tget C.eu) C.uL 0 = true)
    (h4 : checkSufB (ncL n) (tget C.nu) C.uL 0 = true)
    (h5 : checkSufB (cntNC (lE n)) (tget C.et) C.tL 0 = true)
    (hm : chkM n C m = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → f n < A.card → HasCycle A (2 * m + 1) := by
  intro A hA hcard
  have hv' := valid_of_validB hv
  have ht := tabsOK_of_parts h1 h2 h3 h4 h5
  simp only [chkM, Option.isSome_iff_exists] at hm
  obtain ⟨rest, hrest⟩ := hm
  have hkc := key_count hA hcard
  have hSlen := S_length hv' hA (n := n) (uL := C.uL) (tL := C.tL)
  have hSle := S_length_le hv' (A := A)
  have hRle : Rr n A ≤ (n + 3) / 6 := by
    rw [← card_tts]; exact card_le_card sdiff_subset
  exact hasCycle_of_supplies lemmaGStatement_cn
    (chkT_sound hv' ht hA hcard m _ _ _ _ _ _ _ hrest (Nat.zero_le _) (by omega)
      (Nat.zero_le _) hRle)

end Cn
end Erdos883
